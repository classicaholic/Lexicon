from __future__ import annotations

import argparse
import gzip
import io
import json
import re
import sqlite3
import tarfile
import unicodedata
import xml.etree.ElementTree as ET
import zipfile
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

IGNORED_FORM_TAGS = {
    "table-tags",
    "inflection-template",
    "class",
    "romanization",
    "canonical",
}

LATIN_RE = re.compile(r"[A-Za-z]")
DIGIT_RE = re.compile(r"\d")
TRAILING_DIGITS_RE = re.compile(r"\d+$")
GREEK_LETTER_RE = re.compile(r"[\u0370-\u03FF\u1F00-\u1FFF]")
WHITESPACE_RE = re.compile(r"\s+")
ROMAN_NUM_RE = re.compile(r"^[IVXLCDM]+$")
ACCENT_MARKS = {"\u0301", "\u0300", "\u0342"}  # acute, grave, circumflex

LSJ_BIBL_BLOCK_RE = re.compile(r"⟪B⟫[\s\S]*?⟪/B⟫")
LSJ_QUOTE_BLOCK_RE = re.compile(r"⟪G⟫[\s\S]*?⟪/G⟫")
INNER_TAG_RE = re.compile(r"⟪/?[^⟫]+⟫")
LEADING_EN_CONNECTOR_RE = re.compile(
    r"(?:^|[\s,;:—\-])((?:(?:to|in|into|on|upon|at|by|for|from|of|with|without|as|or|and|not|a|an|the)\s+){1,2})$",
    re.IGNORECASE,
)

SHORT_GRAM_ABBREV_RE = re.compile(
    r"^(?:cf|sc|ib|id|v|c|al|om|sq|pl|sg|du|st|et|ex|in\.|op)$",
    re.IGNORECASE,
)

MP_SECTION_RE = re.compile(
    r"(?:⟪S:\d+:[^⟫]*⟫\s*)?(?:\bPass\.|\bMed\.|\bMed\.\s*and\s*Pass\.|\bPass\.\s*and\s*Med\.)",
    re.IGNORECASE,
)

DIALECT_TAGS = {
    "Attic", "Old-Attic", "Epic", "Ionic", "Doric", "Aeolic",
    "Koine", "Poetic", "Homeric", "Byzantine", "Medieval",
    "Laconian", "Boeotian", "Arcadocypriot", "Cypriot", "Cretan",
    "Thessalian", "Lesbian", "Epirote", "post-Classical",
    "post-Homeric", "Macedonian", "Mycenaean", "Choral-Doric",
    "Early", "Classical", "Late",
}

VOICE_TRANS_TAGS = {
    "active", "active-only", "middle", "middle-only",
    "passive", "passive-only", "mediopassive",
    "deponent", "transitive", "intransitive", "ditransitive",
    "reflexive", "reciprocal", "impersonal", "defective",
    "contracted", "uncontracted",
}

GREEK_PREVERBS = (
    "ἀμφι", "ἀμφ",
    "ἀνα", "ἀν",
    "ἀντι", "ἀντ", "ἀνθ",
    "ἀπο", "ἀπ", "ἀφ",
    "δια", "δι",
    "εἰσ", "ἐσ",
    "ἐκ", "ἐξ",
    "ἐν", "ἐμ", "ἐγ",
    "ἐπι", "ἐπ", "ἐφ",
    "κατα", "κατ", "καθ",
    "μετα", "μετ", "μεθ",
    "παρα", "παρ",
    "περι",
    "προσ",
    "προ",
    "συν", "συμ", "συγ", "συλ", "συ",
    "ὑπερ",
    "ὑπο", "ὑπ", "ὑφ",
)

BETA_LETTERS = {
    "a": "α", "b": "β", "g": "γ", "d": "δ", "e": "ε", "z": "ζ",
    "h": "η", "q": "θ", "i": "ι", "k": "κ", "l": "λ", "m": "μ",
    "n": "ν", "c": "ξ", "o": "ο", "p": "π", "r": "ρ", "s": "σ",
    "j": "ς", "t": "τ", "u": "υ", "v": "ϝ", "f": "φ", "x": "χ",
    "y": "ψ", "w": "ω",
}

BETA_DIACRITICS = {
    ")": "\u0313",
    "(": "\u0314",
    "/": "\u0301",
    "\\": "\u0300",
    "=": "\u0342",
    "+": "\u0308",
    "|": "\u0345",
}

POS_NORMALIZE_MAP = {
    "n": "noun",
    "noun": "noun",
    "v": "verb",
    "verb": "verb",
    "a": "adj",
    "adj": "adj",
    "adjective": "adj",
    "p": "pron",
    "pron": "pron",
    "pronoun": "pron",
    "d": "adv",
    "adv": "adv",
    "adverb": "adv",
    "r": "prep",
    "prep": "prep",
    "preposition": "prep",
    "c": "conj",
    "conj": "conj",
    "conjunction": "conj",
    "g": "particle",
    "part": "particle",
    "particle": "particle",
    "l": "article",
    "art": "article",
    "article": "article",
    "m": "num",
    "num": "num",
    "numeral": "num",
    "i": "intj",
    "intj": "intj",
    "interjection": "intj",
    "proper": "name",
    "proper noun": "name",
    "name": "name",
}

MORPHEUS_PERSON_MAP = {"1": "first-person", "2": "second-person", "3": "third-person"}
MORPHEUS_NUMBER_MAP = {"s": "singular", "d": "dual", "p": "plural"}
MORPHEUS_TENSE_MAP = {
    "p": "present",
    "i": "imperfect",
    "f": "future",
    "a": "aorist",
    "r": "perfect",
    "l": "pluperfect",
    "t": "future-perfect",
}
MORPHEUS_MOOD_MAP = {
    "i": "indicative",
    "s": "subjunctive",
    "o": "optative",
    "m": "imperative",
    "n": "infinitive",
    "p": "participle",
}
MORPHEUS_VOICE_MAP = {
    "a": "active",
    "m": "middle",
    "p": "passive",
    "e": "mediopassive",
}
MORPHEUS_GENDER_MAP = {"m": "masculine", "f": "feminine", "n": "neuter"}
MORPHEUS_CASE_MAP = {
    "n": "nominative",
    "g": "genitive",
    "d": "dative",
    "a": "accusative",
    "v": "vocative",
}
MORPHEUS_DEGREE_MAP = {"c": "comparative", "s": "superlative"}

WORD_TAG_MAP = {
    "pres": "present",
    "present": "present",
    "imperf": "imperfect",
    "impf": "imperfect",
    "imperfect": "imperfect",
    "fut": "future",
    "future": "future",
    "aor": "aorist",
    "aorist": "aorist",
    "perf": "perfect",
    "pf": "perfect",
    "perfect": "perfect",
    "plup": "pluperfect",
    "pluperf": "pluperfect",
    "pluperfect": "pluperfect",
    "futperf": "future-perfect",
    "act": "active",
    "active": "active",
    "mid": "middle",
    "middle": "middle",
    "pass": "passive",
    "passive": "passive",
    "mp": "mediopassive",
    "mid/pass": "mediopassive",
    "mediopassive": "mediopassive",
    "ind": "indicative",
    "indic": "indicative",
    "indicative": "indicative",
    "subj": "subjunctive",
    "subjunctive": "subjunctive",
    "opt": "optative",
    "optative": "optative",
    "imperat": "imperative",
    "impv": "imperative",
    "imperative": "imperative",
    "inf": "infinitive",
    "infin": "infinitive",
    "infinitive": "infinitive",
    "part": "participle",
    "ptcp": "participle",
    "participle": "participle",
    "1st": "first-person",
    "1sg": "first-person, singular",
    "1pl": "first-person, plural",
    "2nd": "second-person",
    "2sg": "second-person, singular",
    "2pl": "second-person, plural",
    "3rd": "third-person",
    "3sg": "third-person, singular",
    "3pl": "third-person, plural",
    "sg": "singular",
    "sing": "singular",
    "singular": "singular",
    "du": "dual",
    "dual": "dual",
    "pl": "plural",
    "plur": "plural",
    "plural": "plural",
    "nom": "nominative",
    "nominative": "nominative",
    "gen": "genitive",
    "genitive": "genitive",
    "dat": "dative",
    "dative": "dative",
    "acc": "accusative",
    "accusative": "accusative",
    "voc": "vocative",
    "vocative": "vocative",
    "masc": "masculine",
    "masculine": "masculine",
    "fem": "feminine",
    "feminine": "feminine",
    "neut": "neuter",
    "neuter": "neuter",
    "comp": "comparative",
    "compar": "comparative",
    "cmpr": "comparative",
    "comparative": "comparative",
    "superl": "superlative",
    "super": "superlative",
    "sup": "superlative",
    "supl": "superlative",
    "superlative": "superlative",
    "contr": "contracted",
    "uncontr": "uncontracted",
    "indeclform": "indeclinable",
    "indecl": "indeclinable",
    "invariable": "indeclinable",
    "irreg": "irregular",
    "defect": "defective",
    "defective": "defective",
    "dep": "deponent",
    "deponent": "deponent",
    "trans": "transitive",
    "transitive": "transitive",
    "intr": "intransitive",
    "intransitive": "intransitive",
    "ditrans": "ditransitive",
    "ditransitive": "ditransitive",
    "refl": "reflexive",
    "reflexive": "reflexive",
    "recip": "reciprocal",
    "reciprocal": "reciprocal",
    "impers": "impersonal",
    "impersonal": "impersonal",
    "encl": "enclitic",
    "enclitic": "enclitic",
    "procl": "proclitic",
    "proclitic": "proclitic",
    "postpos": "postpositive",
    "postpositive": "postpositive",
    "crasis": "crasis",
    "elided": "elided",
    "elision": "elision",
    "apoc": "apocopic",
    "apocopic": "apocopic",
    "sync": "syncopated",
    "syncopated": "syncopated",
    "nu_movable": "movable-nu",
    "movable_nu": "movable-nu",
    "movable-nu": "movable-nu",
    "subst": "substantive",
    "substantive": "substantive",
    "attrib": "attributive",
    "attributive": "attributive",
    "pred": "predicative",
    "predicative": "predicative",
    "adv": "adverbial",
    "adverbial": "adverbial",
    "correl": "correlative",
    "correlative": "correlative",
    "dem": "demonstrative",
    "demonstrative": "demonstrative",
    "interrog": "interrogative",
    "interrogative": "interrogative",
    "rel": "relative",
    "relative": "relative",
    "indef": "indefinite",
    "indefinite": "indefinite",
    "pers": "personal",
    "personal": "personal",
    "poss": "possessive",
    "possessive": "possessive",
    "card": "cardinal",
    "cardinal": "cardinal",
    "ord": "ordinal",
    "ordinal": "ordinal",
    "distrib": "distributive",
    "distributive": "distributive",
    "mult": "multiplicative",
    "multiplicative": "multiplicative",
    "alt": "alternative",
    "alternative": "alternative",
    "archaic": "archaic",
    "rare": "rare",
    "attic": "Attic",
    "epic": "Epic",
    "ionic": "Ionic",
    "doric": "Doric",
    "aeolic": "Aeolic",
    "koine": "Koine",
    "poetic": "Poetic",
    "homeric": "Homeric",
    "byzantine": "Byzantine",
    "laconian": "Laconian",
    "boeotian": "Boeotian",
    "arcadocypriot": "Arcadocypriot",
    "cretan": "Cretan",
    "thessalian": "Thessalian",
    "lesbian": "Lesbian",
    "pamphylian": "Pamphylian",
    "delphic": "Delphic",
    "phocian": "Phocian",
    "locrian": "Locrian",
    "elean": "Elean",
    "megarian": "Megarian",
    "corinthian": "Corinthian",
    "argive": "Argive",
    "rhodian": "Rhodian",
    "os_h_on": "os_h_on",
    "os-h-on": "os_h_on",
    "os_a_on": "os_a_on",
    "os-a-on": "os_a_on",
    "os_e_on": "os_e_on",
    "os-e-on": "os_e_on",
    "os_on": "os_on",
    "os-on": "os_on",
    "hs_es": "hs_es",
    "hs-es": "hs_es",
    "us_eia_u": "us_eia_u",
    "us-eia-u": "us_eia_u",
    "us_u": "us_u",
    "us-u": "us_u",
    "wn_on": "wn_on",
    "wn-on": "wn_on",
    "as_aina_an": "as_aina_an",
    "as-aina-an": "as_aina_an",
    "eis_essa_en": "eis_essa_en",
    "eis-essa-en": "eis_essa_en",
    "os_ou": "os_ou",
    "os-ou": "os_ou",
    "h_hs": "h_hs",
    "h-hs": "h_hs",
    "a_hs": "a_hs",
    "a-hs": "a_hs",
    "a_as": "a_as",
    "a-as": "a_as",
    "hs_ou": "hs_ou",
    "hs-ou": "hs_ou",
    "as_ou": "as_ou",
    "as-ou": "as_ou",
    "on_ou": "on_ou",
    "on-ou": "on_ou",
    "is_ews": "is_ews",
    "is-ews": "is_ews",
    "is_idos": "is_idos",
    "is-idos": "is_idos",
    "us_eos": "us_eos",
    "us-eos": "us_eos",
    "us_uos": "us_uos",
    "us-uos": "us_uos",
    "eus_ews": "eus_ews",
    "eus-ews": "eus_ews",
    "ma_matos": "ma_matos",
    "ma-matos": "ma_matos",
    "r_ros": "r_ros",
    "r-ros": "r_ros",
    "n_nos": "n_nos",
    "n-nos": "n_nos",
    "s_tos": "s_tos",
    "s-tos": "s_tos",
    "w_contract": "w_contract",
    "a_contract": "a_contract",
    "e_contract": "e_contract",
    "o_contract": "o_contract",
    "ew_pr": "e_contract",
    "aw_pr": "a_contract",
    "ow_pr": "o_contract",
    "mi_verb": "mi_verb",
    "numi_verb": "mi_verb",
    "ath_h_aor": "root_aorist",
    "ath_w_aor": "root_aorist",
    "ath_u_aor": "root_aorist",
    "root_aor": "root_aorist",
    "aor1": "first_aorist",
    "aor2": "second_aorist",
    "perf1": "first_perfect",
    "perf2": "second_perfect",
    "fut_liquid": "liquid_future",
    "fut_attic": "attic_future",
    "fut_doric": "doric_future",
    "reg_conj": "regular_conjugation",
    "irreg_conj": "irregular",
    "irreg_decl": "irregular",
    "redupl": "reduplicated",
    "augmented": "augmented",
    "unaugmented": "unaugmented",
    # Kaikki forms / senses 감사 결과 추가 매핑
    "declension-1": "first-declension",
    "declension-2": "second-declension",
    "declension-3": "third-declension",
    "alt-of": "alternative",
    "middle-infinitive": "middle, infinitive",
    "active-infinitive": "active, infinitive",
    "passive-infinitive": "passive, infinitive",
    "mediopassive-infinitive": "mediopassive, infinitive",
    "with movable nu": "movable-nu",
    "without movable nu": "without-movable-nu",
    "in attic": "Attic",
    "old-attic": "Old-Attic",
    "medieval": "Medieval",
    "cypriot": "Cypriot",
    "post-classical": "post-Classical",
    "epirote": "Epirote",
    "imperfective": "imperfective",
    "past": "past",
    "with-genitive": "with-genitive",
    "with-dative": "with-dative",
    "with-accusative": "with-accusative",
    "with-infinitive": "with-infinitive",
    "in-plural": "in-plural",
    "in-compounds": "in-compounds",
    "absolute": "absolute",
    "of persons": "of-persons",
    "of things": "of-things",
    "of time": "of-time",
    "of place": "of-place",
    "figuratively": "figuratively",
    "broadly": "broadly",
    "euphemistic": "euphemistic",
    "historical": "historical",
    "rhetoric": "rhetoric",
    "discourse": "discourse",
    "literary": "literary",
    "usually": "usually",
    "often": "often",
    "especially": "especially",
    "sometimes": "sometimes",
    "uncommon": "uncommon",
    "proscribed": "proscribed",
    "hypercorrect": "hypercorrect",
    "morpheme": "morpheme",
    "noun-from-verb": "noun-from-verb",
    "letter": "letter",
    "abbreviation": "abbreviation",
    "diminutive": "diminutive",
    "contraction": "contraction",
    "particle": "particle",
    "adverb": "adverb",
    "pronoun": "pronoun",
    "prefix": "prefix",
    "stressed": "stressed",
    "unstressed": "unstressed",
    "emphatic": "emphatic",
    "uppercase": "uppercase",
    "lowercase": "lowercase",
    "before-vowel": "before-vowel",
    "used before a vowel to ease pronunciation": "before-vowel",
    "before consonants": "before-consonant",
    "before a labial": "before-labial",
    "before rough breathing": "before-rough-breathing",
    "before a rough breathing": "before-rough-breathing",
    "before the rough breathing": "before-rough-breathing",
    "before /h/": "before-rough-breathing",
    "before smooth breathing": "before-smooth-breathing",
    "before a smooth breathing": "before-smooth-breathing",
    "before the smooth breathing": "before-smooth-breathing",
    "with rough breathing": "with-rough-breathing",
    "with smooth breathing": "with-smooth-breathing",
    "as necessary for meter": "metri-causa",
    "for the sake of meter": "metri-causa",
    "for metrical purposes": "metri-causa",
    "for meter": "metri-causa",
    # 동의어 통합 및 문법·법 지배·방언 확장
    "of a person": "of-persons",
    "of people": "of-persons",
    "of person": "of-persons",
    "of men": "of-men",
    "of places": "of-place",
    "after homer": "post-Homeric",
    "post-homeric": "post-Homeric",
    "before a consonant": "before-consonant",
    "before a word beginning in a vowel": "before-vowel",
    "used before /h/": "before-rough-breathing",
    "before vovels with rough breathing": "before-rough-breathing",
    "without rough breathing": "without-rough-breathing",
    "in koine": "Koine",
    "in attic and koine": "Attic, Koine",
    "in poetry": "Poetic",
    "in prose": "in-prose",
    "in tragic dialect": "in-tragic-dialect",
    "in tmesis": "in-tmesis",
    "reduplication": "reduplicated",
    "variant": "alternative",
    "adjective": "adjective",
    "determiner": "determiner",
    "ambitransitive": "ambitransitive",
    "plural-normally": "plural-normally",
    "uncountable": "uncountable",
    "countable": "countable",
    "collective": "collective",
    "proximal": "proximal",
    "negative": "negative",
    "modal": "modal",
    "with indicative": "with-indicative",
    "with-indicative": "with-indicative",
    "with subjunctive": "with-subjunctive",
    "with-subjunctive": "with-subjunctive",
    "with optative": "with-optative",
    "with-optative": "with-optative",
    "in indirect questions": "in-indirect-questions",
    "in-indirect-questions": "in-indirect-questions",
    "ellipsis": "ellipsis",
    "literally": "literally",
    "metonymically": "metonymically",
    "vulgar": "vulgar",
    "macedonian": "Macedonian",
    "mycenaean": "Mycenaean",
    "choral-doric": "Choral-Doric",
    # senses.tags 감사 반영 — ① 기존 표준 태그 문장형 동의어 흡수
    "construed with the genitive": "with-genitive",
    "takes the genitive case": "with-genitive",
    "construed with the dative": "with-dative",
    "construed with a dative": "with-dative",
    "construed with the accusative": "with-accusative",
    "with the infinitive": "with-infinitive",
    "construed with the infinitive": "with-infinitive",
    "used with infinitive": "with-infinitive",
    "with the indicative": "with-indicative",
    "in nominative": "nominative",
    "in the dative": "dative",
    "in the vocative": "vocative",
    "in the dual": "dual",
    "in the first-person": "first-person",
    "in masculine": "masculine",
    "in feminine": "feminine",
    "in neuter": "neuter",
    "in neuter form": "neuter",
    "in neuter plural": "neuter, plural",
    "in the neuter plural": "neuter, plural",
    "in present": "present",
    "in aorist": "aorist",
    "in the aorist": "aorist",
    "in second aorist": "second_aorist",
    "in the second aorist": "second_aorist",
    "of 2nd aorist": "second_aorist",
    "in perfect": "perfect",
    "in perfect passive": "perfect, passive",
    "in the perfect passive": "perfect, passive",
    "in the passive": "passive",
    "in the passive voice": "passive",
    "in the middle voice": "middle",
    "in the mediopassive form": "mediopassive",
    "in middle or passive": "mediopassive",
    "in imperative": "imperative",
    "in participle": "participle",
    "in comparative": "comparative",
    "in the negative": "negative",
    "as substantive": "substantive",
    "as a substantive": "substantive",
    "as a noun": "substantive",
    "as adverb": "adverbial",
    "as an adverb": "adverbial",
    "syncope": "syncopated",
    "metaphoric": "figuratively",
    "capitalized": "uppercase",
    "not countable": "uncountable",
    "in particular": "especially",
    "of a place": "of-place",
    "of location": "of-place",
    "of locations": "of-place",
    "of humans": "of-persons",
    "of human": "of-persons",
    "of human beings": "of-persons",
    "of a time": "of-time",
    "in epic": "Epic",
    "in homer": "Homeric",
    "in the odyssey": "Homeric",
    "in ionic": "Ionic",
    "in laconia": "Laconian",
    "in sparta": "Laconian",
    "in cyprus": "Cypriot",
    "in crete": "Cretan",
    "in boeotia": "Boeotian",
    "in thessaly": "Thessalian",
    "in elis": "Elean",
    "in macedonia": "Macedonian",
    "in arcadia": "Arcadocypriot",
    "in tragic": "in-tragic-dialect",
    "in tragedy": "in-tragic-dialect",
    "in athens": "Attic",
    "in attic and prose": "Attic, in-prose",
    "in attic prose": "Attic, in-prose",
    "in epic and ionic": "Epic, Ionic",
    "mediaeval": "Medieval",
    "in the byzantine empire": "Byzantine",
    "in egypt": "Egyptian",
    "in egyptian": "Egyptian",
    "in rome": "Roman",
    "ancient-rome": "Roman",
    # senses.tags 감사 반영 — ② 핵심 문법·통사·어조·시대 태그
    "noun": "noun",
    "verb": "verb",
    "numeral": "numeral",
    "suffix": "suffix",
    "character": "character",
    "punctuation": "punctuation",
    "diacritic": "diacritic",
    "root": "root",
    "demonym": "demonym",
    "patronymic": "patronymic",
    "nonce-word": "nonce-word",
    "acronym": "acronym",
    "not-comparable": "not-comparable",
    "no-superlative": "no-superlative",
    "suppletive": "suppletive",
    "relational": "relational",
    "medial": "medial",
    "copulative": "copulative",
    "causative": "causative",
    "iterative": "iterative",
    "stative": "stative",
    "desiderative": "desiderative",
    "adjectival": "adjectival",
    "as adjective": "adjectival",
    "as an adjective": "adjectival",
    "used adjectivally": "adjectival",
    "oblique": "oblique",
    "in oblique cases": "oblique",
    "locative": "locative",
    "instrumental": "instrumental",
    "absolutive": "absolutive",
    "partitive": "partitive",
    "anaphoric": "anaphoric",
    "conditional": "conditional",
    "temporal": "temporal",
    "definite": "definite",
    "inanimate": "inanimate",
    "animate": "animate",
    "abstract": "abstract",
    "in the abstract": "abstract",
    "concrete": "concrete",
    "in the concrete": "concrete",
    "with article": "with-article",
    "with the article": "with-article",
    "with-definite-article": "with-article",
    "with the definite article": "with-article",
    "without article": "without-article",
    "without-noun": "without-noun",
    "without a noun": "without-noun",
    "with participle": "with-participle",
    "with a participle": "with-participle",
    "with cognate accusative": "with-cognate-accusative",
    "construed with a cognate accusative": "with-cognate-accusative",
    "with double accusative": "with-double-accusative",
    "with duplicate accusative": "with-double-accusative",
    "construed with a duplicated accusative": "with-double-accusative",
    "with negative": "with-negative",
    "with a negative": "with-negative",
    "with negatives": "with-negative",
    "after negatives": "with-negative",
    "after a negative": "with-negative",
    "with aorist": "with-aorist",
    "with present": "with-present",
    "with imperfect": "with-imperfect",
    "with comparative": "with-comparative",
    "with superlative": "with-superlative",
    "with a superlative": "with-superlative",
    "in active sense": "in-active-sense",
    "with active meaning": "in-active-sense",
    "in middle sense": "in-middle-sense",
    "in passive sense": "in-passive-sense",
    "in a passive sense": "in-passive-sense",
    "with passive meaning": "in-passive-sense",
    "with passive sense": "in-passive-sense",
    "in present sense": "in-present-sense",
    "with present sense": "in-present-sense",
    "with a present sense": "in-present-sense",
    "in subordinate clauses": "in-subordinate-clauses",
    "in a subordinate clause": "in-subordinate-clauses",
    "in the subordinate clause": "in-subordinate-clauses",
    "in dependent clauses": "in-subordinate-clauses",
    "in main clauses": "in-main-clauses",
    "in a main clause": "in-main-clauses",
    "in the main clause": "in-main-clauses",
    "in independent clauses": "in-main-clauses",
    "in an independent clause": "in-main-clauses",
    "in phrases": "in-phrases",
    "in oaths": "in-oaths",
    "in oath formulae": "in-oaths",
    "idiomatic": "idiomatic",
    "onomatopoeic": "onomatopoeic",
    "indirect": "indirect",
    "affirmative": "affirmative",
    "repeated": "repeated",
    "intensifier": "intensifier",
    "reconstruction": "reconstruction",
    "nonstandard": "nonstandard",
    "obsolete": "obsolete",
    "gender-neutral": "gender-neutral",
    "feminine-usually": "feminine-usually",
    "derogatory": "derogatory",
    "humorous": "humorous",
    "ironic": "ironic",
    "slang": "slang",
    "familiar": "familiar",
    "endearing": "endearing",
    "offensive": "offensive",
    "childish": "childish",
    "in bad sense": "in-bad-sense",
    "in a bad sense": "in-bad-sense",
    "in negative sense": "in-bad-sense",
    "in a negative sense": "in-bad-sense",
    "in good sense": "in-good-sense",
    "in a good sense": "in-good-sense",
    "in hostile sense": "in-hostile-sense",
    "in a hostile sense": "in-hostile-sense",
    "in neutral sense": "in-neutral-sense",
    "in a neutral sense": "in-neutral-sense",
    "also": "also",
    "mainly": "mainly",
    "specifically": "specifically",
    "specific": "specifically",
    "possibly": "possibly",
    "extended": "extended",
    "early": "Early",
    "in earlier writers": "Early",
    "in early writers": "Early",
    "classical": "Classical",
    "late": "Late",
    "in later writers": "Late",
    "in later greek": "Late",
    "in the later language": "Late",
    "roman": "Roman",
    "egyptian": "Egyptian",
    "judaism": "Judaism",
    "old-persian": "Old-Persian",
    "in the new testament": "New-Testament",
    "in new testament of the bible": "New-Testament",
    "in the septuagint": "Septuagint",
    "in inscriptions": "in-inscriptions",
    "in papyrous": "in-papyri",
    "in papyri": "in-papyri",
}

CANONICAL_TAG_ORDER: dict[str, tuple[int, int]] = {
    "nominative": (20, 1),
    "genitive": (20, 2),
    "dative": (20, 3),
    "accusative": (20, 4),
    "vocative": (20, 5),
    "first-person": (30, 1),
    "second-person": (30, 2),
    "third-person": (30, 3),
    "singular": (40, 1),
    "singular-only": (40, 1),
    "dual": (40, 2),
    "plural": (40, 3),
    "plural-only": (40, 3),
    "masculine": (50, 1),
    "feminine": (50, 2),
    "neuter": (50, 3),
    "common": (50, 4),
    "present": (60, 1),
    "imperfect": (60, 2),
    "future": (60, 3),
    "aorist": (60, 4),
    "perfect": (60, 5),
    "pluperfect": (60, 6),
    "future-perfect": (60, 7),
    "active": (70, 1),
    "active-only": (70, 1),
    "middle": (70, 2),
    "middle-only": (70, 2),
    "passive": (70, 3),
    "passive-only": (70, 3),
    "mediopassive": (70, 4),
    "deponent": (70, 5),
    "indicative": (80, 1),
    "subjunctive": (80, 2),
    "optative": (80, 3),
    "imperative": (80, 4),
    "infinitive": (80, 5),
    "participle": (80, 6),
    "verbal-adjective": (80, 7),
    "gerundive": (80, 8),
    "positive": (90, 1),
    "comparative": (90, 2),
    "superlative": (90, 3),
    "first-declension": (100, 1),
    "second-declension": (100, 2),
    "third-declension": (100, 3),
    "indeclinable": (100, 4),
    "irregular": (100, 5),
    "defective": (100, 6),
    "contracted": (100, 7),
    "uncontracted": (100, 8),
    "regular_conjugation": (100, 9),
    "transitive": (110, 1),
    "intransitive": (110, 2),
    "ditransitive": (110, 3),
    "reflexive": (110, 4),
    "reciprocal": (110, 5),
    "impersonal": (110, 6),
    "enclitic": (110, 7),
    "proclitic": (110, 8),
    "postpositive": (110, 9),
    "crasis": (110, 10),
    "elided": (110, 11),
    "elision": (110, 11),
    "apocopic": (110, 12),
    "syncopated": (110, 13),
    "movable-nu": (110, 14),
    "substantive": (110, 15),
    "attributive": (110, 16),
    "predicative": (110, 17),
    "adverbial": (110, 18),
    "correlative": (110, 19),
    "demonstrative": (110, 20),
    "interrogative": (110, 21),
    "relative": (110, 22),
    "indefinite": (110, 23),
    "personal": (110, 24),
    "possessive": (110, 25),
    "cardinal": (110, 26),
    "ordinal": (110, 27),
    "distributive": (110, 28),
    "multiplicative": (110, 29),
    "form-of": (110, 30),
    "alternative": (110, 31),
    "archaic": (110, 32),
    "rare": (110, 33),
    "Attic": (120, 1),
    "Epic": (120, 2),
    "Homeric": (120, 3),
    "Ionic": (120, 4),
    "Doric": (120, 5),
    "Aeolic": (120, 6),
    "Koine": (120, 7),
    "Poetic": (120, 8),
    "Byzantine": (120, 9),
    "Laconian": (120, 10),
    "Boeotian": (120, 11),
    "Arcadocypriot": (120, 12),
    "Cretan": (120, 13),
    "Thessalian": (120, 14),
    "Lesbian": (120, 15),
    "Pamphylian": (120, 16),
    "Delphic": (120, 17),
    "Phocian": (120, 18),
    "Locrian": (120, 19),
    "Elean": (120, 20),
    "Megarian": (120, 21),
    "Corinthian": (120, 22),
    "Argive": (120, 23),
    "Rhodian": (120, 24),
    "os_h_on": (130, 1),
    "os_e_on": (130, 2),
    "os_a_on": (130, 3),
    "os_on": (130, 4),
    "hs_es": (130, 5),
    "us_eia_u": (130, 6),
    "us_u": (130, 7),
    "wn_on": (130, 8),
    "as_aina_an": (130, 9),
    "eis_essa_en": (130, 10),
    "os_ou": (130, 11),
    "h_hs": (130, 12),
    "a_hs": (130, 13),
    "a_as": (130, 14),
    "hs_ou": (130, 15),
    "as_ou": (130, 16),
    "on_ou": (130, 17),
    "is_ews": (130, 18),
    "is_idos": (130, 19),
    "us_eos": (130, 20),
    "us_uos": (130, 21),
    "eus_ews": (130, 22),
    "ma_matos": (130, 23),
    "r_ros": (130, 24),
    "n_nos": (130, 25),
    "s_tos": (130, 26),
    "w_contract": (140, 1),
    "a_contract": (140, 2),
    "e_contract": (140, 3),
    "o_contract": (140, 4),
    "mi_verb": (140, 5),
    "root_aorist": (140, 6),
    "first_aorist": (140, 7),
    "second_aorist": (140, 8),
    "first_perfect": (140, 9),
    "second_perfect": (140, 10),
    "liquid_future": (140, 11),
    "attic_future": (140, 12),
    "doric_future": (140, 13),
    "reduplicated": (140, 14),
    "augmented": (140, 15),
    "unaugmented": (140, 16),
    "particle": (10, 1),
    "adverb": (10, 2),
    "pronoun": (10, 3),
    "prefix": (10, 4),
    "contraction": (10, 5),
    "morpheme": (10, 6),
    "noun-from-verb": (10, 7),
    "letter": (10, 8),
    "abbreviation": (10, 9),
    "diminutive": (10, 10),
    "imperfective": (60, 8),
    "past": (60, 9),
    "with-genitive": (110, 34),
    "with-dative": (110, 35),
    "with-accusative": (110, 36),
    "with-infinitive": (110, 37),
    "in-plural": (110, 38),
    "in-compounds": (110, 39),
    "absolute": (110, 40),
    "of-persons": (110, 41),
    "of-things": (110, 42),
    "of-time": (110, 43),
    "of-place": (110, 44),
    "figuratively": (110, 45),
    "broadly": (110, 46),
    "euphemistic": (110, 47),
    "historical": (110, 48),
    "rhetoric": (110, 49),
    "discourse": (110, 50),
    "literary": (110, 51),
    "usually": (110, 52),
    "often": (110, 53),
    "especially": (110, 54),
    "sometimes": (110, 55),
    "uncommon": (110, 56),
    "proscribed": (110, 57),
    "hypercorrect": (110, 58),
    "without-movable-nu": (115, 1),
    "before-vowel": (115, 2),
    "before-consonant": (115, 3),
    "before-labial": (115, 4),
    "before-rough-breathing": (115, 5),
    "before-smooth-breathing": (115, 6),
    "with-rough-breathing": (115, 7),
    "with-smooth-breathing": (115, 8),
    "stressed": (115, 9),
    "unstressed": (115, 10),
    "emphatic": (115, 11),
    "uppercase": (115, 12),
    "lowercase": (115, 13),
    "metri-causa": (115, 14),
    "Old-Attic": (120, 25),
    "Medieval": (120, 26),
    "Cypriot": (120, 27),
    "post-Classical": (120, 28),
    "Epirote": (120, 29),
    "post-Homeric": (120, 30),
    "Macedonian": (120, 31),
    "Mycenaean": (120, 32),
    "Choral-Doric": (120, 33),
    "in-tragic-dialect": (120, 34),
    "adjective": (10, 11),
    "determiner": (10, 12),
    "ambitransitive": (110, 4),
    "plural-normally": (110, 38),
    "uncountable": (110, 59),
    "countable": (110, 60),
    "collective": (110, 61),
    "proximal": (110, 62),
    "negative": (110, 63),
    "modal": (110, 64),
    "with-indicative": (110, 65),
    "with-subjunctive": (110, 66),
    "with-optative": (110, 67),
    "in-indirect-questions": (110, 68),
    "ellipsis": (110, 69),
    "literally": (110, 70),
    "metonymically": (110, 71),
    "in-prose": (110, 72),
    "in-tmesis": (110, 73),
    "of-men": (110, 74),
    "vulgar": (110, 75),
    "without-rough-breathing": (115, 15),
    # senses.tags 감사 확장 정렬 순서
    "noun": (10, 13),
    "verb": (10, 14),
    "numeral": (10, 15),
    "suffix": (10, 16),
    "character": (10, 17),
    "punctuation": (10, 18),
    "diacritic": (10, 19),
    "root": (10, 20),
    "demonym": (10, 21),
    "patronymic": (10, 22),
    "nonce-word": (10, 23),
    "acronym": (10, 24),
    "not-comparable": (90, 4),
    "no-superlative": (90, 5),
    "suppletive": (100, 10),
    "relational": (110, 76),
    "medial": (110, 77),
    "copulative": (110, 78),
    "causative": (110, 79),
    "iterative": (110, 80),
    "stative": (110, 81),
    "desiderative": (110, 82),
    "adjectival": (110, 83),
    "oblique": (110, 84),
    "locative": (110, 85),
    "instrumental": (110, 86),
    "absolutive": (110, 87),
    "partitive": (110, 88),
    "anaphoric": (110, 89),
    "conditional": (110, 90),
    "temporal": (110, 91),
    "definite": (110, 92),
    "inanimate": (110, 93),
    "animate": (110, 94),
    "abstract": (110, 95),
    "concrete": (110, 96),
    "with-article": (110, 97),
    "without-article": (110, 98),
    "without-noun": (110, 99),
    "with-participle": (110, 100),
    "with-cognate-accusative": (110, 101),
    "with-double-accusative": (110, 102),
    "with-negative": (110, 103),
    "with-aorist": (110, 104),
    "with-present": (110, 105),
    "with-imperfect": (110, 106),
    "with-comparative": (110, 107),
    "with-superlative": (110, 108),
    "in-active-sense": (110, 109),
    "in-middle-sense": (110, 110),
    "in-passive-sense": (110, 111),
    "in-present-sense": (110, 112),
    "in-subordinate-clauses": (110, 113),
    "in-main-clauses": (110, 114),
    "in-phrases": (110, 115),
    "in-oaths": (110, 116),
    "idiomatic": (110, 117),
    "onomatopoeic": (110, 118),
    "indirect": (110, 119),
    "affirmative": (110, 120),
    "repeated": (110, 121),
    "intensifier": (110, 122),
    "reconstruction": (110, 123),
    "nonstandard": (110, 124),
    "obsolete": (110, 125),
    "gender-neutral": (110, 126),
    "feminine-usually": (110, 127),
    "derogatory": (110, 128),
    "humorous": (110, 129),
    "ironic": (110, 130),
    "slang": (110, 131),
    "familiar": (110, 132),
    "endearing": (110, 133),
    "offensive": (110, 134),
    "childish": (110, 135),
    "in-bad-sense": (110, 136),
    "in-good-sense": (110, 137),
    "in-hostile-sense": (110, 138),
    "in-neutral-sense": (110, 139),
    "also": (110, 140),
    "mainly": (110, 141),
    "specifically": (110, 142),
    "possibly": (110, 143),
    "extended": (110, 144),
    "Early": (120, 35),
    "Classical": (120, 36),
    "Late": (120, 37),
    "Roman": (120, 38),
    "Egyptian": (120, 39),
    "Judaism": (120, 40),
    "Old-Persian": (120, 41),
    "New-Testament": (120, 42),
    "Septuagint": (120, 43),
    "in-inscriptions": (120, 44),
    "in-papyri": (120, 45),
}

CORE_MORPH_SLOTS = {20, 30, 40, 50, 60, 70, 80, 90}
TAG_TO_CORE_SLOT: dict[str, int] = {
    tag: order_pair[0]
    for tag, order_pair in CANONICAL_TAG_ORDER.items()
    if order_pair[0] in CORE_MORPH_SLOTS
}

LSJ_GRAM_ABBREV_RE = re.compile(
    r"^(?:cf\.|v\.l\.|f\.l\.|s\.v\.l\.|abs\.|med\.|pass\.|act\.|impf\.|aor\.|fut\.|pf\.|plpf\.|"
    r"inf\.|part\.|subj\.|opt\.|impv\.|imper\.|c\.|etc\.|ib\.|id\.|sc\.|sq\.|sqq\.|prob\.|dub\.|"
    r"falsa|fort\.|leg\.|om\.|codd\.|al\.|poet\.|adv\.|subst\.|adj\.|opp\.|freq\.|later|prop\.|"
    r"metaph\.|esp\.|gen\.|dat\.|acc\.|nom\.|voc\.|sg\.|pl\.|du\.|masc\.|fem\.|neut\.|dim\.|"
    r"comp\.|superl\.|intr\.|trans\.|impers\.|dep\.|att\.|ion\.|dor\.|aeol\.|ep\.|hom\.|lacon\.|"
    r"boeot\.|cret\.|cypr\.|thess\.|lesb\.|arc\.|pamph\.|delph\.|phoc\.|locr\.|el\.|meg\.|"
    r"cor\.|arg\.|rhod\.|ther\.|co\.|heracl\.|syrac\.|tarent\.|inscrr\.|inscr\.|pap\.|schol\.|"
    r"lex\.|gramm\.|gloss\.|v\.|s\.v\.|sub|ap\.|e\.g\.|i\.e\.|viz\.|scil\.|fortasse|sensu|"
    r"euphem\.|iron\.|parod\.|proverb\.|ellipt\.|pleonast\.|brachylog\.|periphr\.|absol\.|"
    r"with\s+plpf\.\s+pass\.|c\.\s+dat\.\s+pers\.|c\.\s+gen\.|c\.\s+acc\.|c\.\s+inf\.)$",
    re.IGNORECASE,
)


NOISE_RAW_TAGS = {
    "table-tags", "inflection-template", "class", "romanization", "canonical",
    "term", "pofs", "no-table-tags", "empty-gloss", "error-unknown-tag",
    "error-unrecognized-form", "greek", "no-gloss", "ancient-greek",
    "in dictionaries?",
}


class TagAuditTracker:
    """출처별 원시 태그 -> 단일화 표준 태그 변환 실측 통계를 수집합니다."""

    def __init__(self) -> None:
        self.mapped: dict[str, dict[tuple[str, str], int]] = defaultdict(lambda: defaultdict(int))
        self.dropped: dict[str, dict[str, int]] = defaultdict(lambda: defaultdict(int))
        self.passthrough: dict[str, dict[str, int]] = defaultdict(lambda: defaultdict(int))
        self.lsj_gen: dict[tuple[str, str], int] = defaultdict(int)

    def record_drop(self, source: str, raw_tok: str) -> None:
        self.dropped[source][raw_tok] += 1

    def record_map(self, source: str, raw_tok: str, canonical_tok: str) -> None:
        if raw_tok == canonical_tok:
            self.passthrough[source][canonical_tok] += 1
        else:
            self.mapped[source][(raw_tok, canonical_tok)] += 1

    def record_lsj_gen(self, raw_gen: str, normalized_desc: str) -> None:
        self.lsj_gen[(raw_gen, normalized_desc)] += 1

    def to_dict(self) -> dict[str, Any]:
        out_sources: dict[str, Any] = {}
        all_sources = sorted(
            set(self.mapped.keys()) | set(self.dropped.keys()) | set(self.passthrough.keys())
        )
        for src in all_sources:
            mapped_sorted = sorted(
                ((r, c, cnt) for (r, c), cnt in self.mapped[src].items()),
                key=lambda x: (-x[2], x[0], x[1]),
            )
            dropped_sorted = sorted(self.dropped[src].items(), key=lambda x: (-x[1], x[0]))
            pass_sorted = sorted(self.passthrough[src].items(), key=lambda x: (-x[1], x[0]))
            out_sources[src] = {
                "transformed_total": sum(x[2] for x in mapped_sorted),
                "dropped_total": sum(x[1] for x in dropped_sorted),
                "passthrough_total": sum(x[1] for x in pass_sorted),
                "transformed": [[r, c, cnt] for r, c, cnt in mapped_sorted],
                "dropped": [[r, cnt] for r, cnt in dropped_sorted],
                "passthrough_top": [[c, cnt] for c, cnt in pass_sorted[:80]],
            }
        lsj_sorted = sorted(
            ((r, d, cnt) for (r, d), cnt in self.lsj_gen.items()),
            key=lambda x: (-x[2], x[0]),
        )
        return {
            "generated_at": datetime.now(timezone.utc).isoformat(),
            "sources": out_sources,
            "lsj_gen": [[r, d, cnt] for r, d, cnt in lsj_sorted],
        }


_ACTIVE_TAG_TRACKER: TagAuditTracker | None = None


def canonicalize_tags_list(raw_tags: list[str], source: str | None = None) -> list[str]:
    cleaned: list[str] = []
    seen: set[str] = set()
    tracker = _ACTIVE_TAG_TRACKER if source else None

    for t in raw_tags:
        tok = t.strip()
        if not tok:
            continue
        tok_low = tok.lower()
        if tok_low in NOISE_RAW_TAGS:
            if tracker is not None:
                tracker.record_drop(source, tok)
            continue
        mapped = WORD_TAG_MAP.get(tok_low)
        if mapped is not None:
            if tracker is not None:
                tracker.record_map(source, tok, mapped)
            sub_parts = mapped.split(", ")
        else:
            # 자유 서술형 주석 내부의 쉼표(,)로 인해 DB/UI 태그 분리가 깨지지 않도록 세미콜론으로 치환
            safe_tok = tok.replace(", ", "; ").replace(",", ";") if "," in tok else tok
            if tracker is not None:
                tracker.record_map(source, tok, safe_tok)
            sub_parts = [safe_tok]
        for sub in sub_parts:
            sub_clean = sub.strip()
            if sub_clean and sub_clean.lower() not in NOISE_RAW_TAGS and sub_clean not in seen:
                seen.add(sub_clean)
                cleaned.append(sub_clean)

    cleaned.sort(
        key=lambda tok: (
            CANONICAL_TAG_ORDER.get(tok, CANONICAL_TAG_ORDER.get(tok.lower(), (110, 50))),
            tok,
        )
    )
    return cleaned


def canonicalize_tags_str(tags_str: str | None) -> str | None:
    if not tags_str:
        return None
    ordered = canonicalize_tags_list([t.strip() for t in tags_str.split(",") if t.strip()])
    return ", ".join(ordered) if ordered else None


def normalize_pos(raw_pos: str | None) -> str | None:
    if not raw_pos:
        return None
    return POS_NORMALIZE_MAP.get(raw_pos.strip().lower())


def beta_to_unicode(text: str) -> str:
    if not text or not LATIN_RE.search(text):
        return text

    out: list[str] = []
    upper_next = False
    pending_marks: list[str] = []

    for ch in text:
        if ch == "*":
            upper_next = True
            continue
        if ch in ("_", "^"):
            continue
        if ch in BETA_DIACRITICS:
            mark = BETA_DIACRITICS[ch]
            if upper_next:
                pending_marks.append(mark)
            elif out:
                out.append(mark)
            continue

        lower = ch.lower()
        if lower in BETA_LETTERS:
            grk = BETA_LETTERS[lower]
            if upper_next or ch.isupper():
                grk = grk.upper()
                upper_next = False
            out.append(grk)
            if pending_marks:
                out.extend(pending_marks)
                pending_marks.clear()
        else:
            upper_next = False
            pending_marks.clear()
            out.append(ch)

    joined = unicodedata.normalize("NFC", "".join(out))
    chars = list(joined)
    for i, c in enumerate(chars):
        if c not in ("σ", "ς"):
            continue
        prev_grk = i > 0 and bool(GREEK_LETTER_RE.match(chars[i - 1]))
        next_grk = i + 1 < len(chars) and bool(GREEK_LETTER_RE.match(chars[i + 1]))
        if c == "σ" and prev_grk and not next_grk:
            chars[i] = "ς"
        elif c == "ς" and next_grk:
            chars[i] = "σ"
    return "".join(chars)


def clean_greek_text(text: str) -> str:
    if not text:
        return ""
    decomposed = unicodedata.normalize("NFD", text.strip())
    filtered = "".join(ch for ch in decomposed if ch not in ("\u0304", "\u0306"))
    return unicodedata.normalize("NFC", filtered)


def normalize_form_orthography(form_text: str, lemma_text: str) -> str:
    """
    1) 소문자 표제어(일반 어휘) 하위 굴절형의 문두 대문자를 소문자로 정규화 (Οἷον -> οἷον)
    2) 전접어 연접으로 붙은 어말 제2 액센트 제거 (οἷόν, οἷὸν -> οἷον)
    3) 문중 연음으로 변한 어말 억음부호(`)를 사전 기본형 예음부호(´)로 환원 (ἀγαθὸς -> ἀγαθός)
    """
    if not form_text:
        return form_text

    form_nfc = unicodedata.normalize("NFC", form_text)
    if lemma_text:
        lemma_nfc = unicodedata.normalize("NFC", lemma_text)
        lemma_first = next((ch for ch in lemma_nfc if unicodedata.category(ch).startswith("L")), None)
        if lemma_first and unicodedata.category(lemma_first) == "Ll":
            for idx, ch in enumerate(form_nfc):
                if unicodedata.category(ch).startswith("L"):
                    if ch != ch.lower():
                        form_nfc = unicodedata.normalize("NFC", form_nfc[:idx] + ch.lower() + form_nfc[idx + 1 :])
                    break

    norm_tokens: list[str] = []
    for tok in form_nfc.split(" "):
        nfd = unicodedata.normalize("NFD", tok)
        acc_positions = [i for i, ch in enumerate(nfd) if ch in ACCENT_MARKS]
        if len(acc_positions) >= 2:
            last_idx = acc_positions[-1]
            nfd = nfd[:last_idx] + nfd[last_idx + 1 :]
        nfd = nfd.replace("\u0300", "\u0301")
        norm_tokens.append(unicodedata.normalize("NFC", nfd))

    return " ".join(norm_tokens)


def clean_lsj_headword(raw_hw: str) -> str:
    if not raw_hw:
        return ""
    primary = re.split(r"[,;]", raw_hw, maxsplit=1)[0].strip()
    primary = primary.replace("-", "").replace("†", "").replace("*", "")
    primary = TRAILING_DIGITS_RE.sub("", primary).strip()
    return clean_greek_text(beta_to_unicode(primary))


def make_search_key(text: str) -> str:
    if not text:
        return ""
    decomposed = unicodedata.normalize("NFD", text.strip())
    stripped = "".join(ch for ch in decomposed if unicodedata.category(ch) != "Mn")
    return unicodedata.normalize("NFC", stripped).lower().replace("ς", "σ")


def is_valid_greek_token(text: str) -> bool:
    if not text or text == "-":
        return False
    if LATIN_RE.search(text) or DIGIT_RE.search(text):
        return False
    return bool(GREEK_LETTER_RE.search(text))


def infer_pos_from_headword(headword: str) -> str:
    if headword.endswith(("ω", "ῶ", "μι", "μαι")):
        return "verb"
    if headword.endswith(("ως", "ῶς")):
        return "adv"
    return "unknown"


def generate_lemma_variants(lemma_clean: str, pos: str | None) -> list[str]:
    variants = [lemma_clean]
    if pos in ("verb", None, "unknown"):
        if lemma_clean.endswith("ῶ"):
            stem = lemma_clean[:-1]
            variants.extend([stem + "άω", stem + "έω", stem + "όω"])
        elif lemma_clean.endswith("ῶμαι"):
            stem = lemma_clean[:-4]
            variants.extend([stem + "άομαι", stem + "έομαι", stem + "όομαι"])
        elif lemma_clean.endswith(("άω", "έω", "όω")):
            variants.append(lemma_clean[:-2] + "ῶ")
        elif lemma_clean.endswith(("άομαι", "έομαι", "όομαι")):
            variants.append(lemma_clean[:-5] + "ῶμαι")
    return variants


def parse_morpheus_tag_string(raw_code: str, dialect_raw: str = "") -> tuple[str | None, str | None]:
    code = raw_code.strip()
    if not code:
        return None, None

    pos: str | None = None
    tags: list[str] = []

    if len(code) == 9 and (code[0].lower() in POS_NORMALIZE_MAP or code[0] == "-"):
        c0 = code[0].lower()
        pos = POS_NORMALIZE_MAP.get(c0)
        if c0 == "u":
            return None, None

        tense = MORPHEUS_TENSE_MAP.get(code[3].lower())
        voice = MORPHEUS_VOICE_MAP.get(code[5].lower())
        mood = MORPHEUS_MOOD_MAP.get(code[4].lower())
        person = MORPHEUS_PERSON_MAP.get(code[1])
        gender = MORPHEUS_GENDER_MAP.get(code[6].lower())
        case = MORPHEUS_CASE_MAP.get(code[7].lower())
        number = MORPHEUS_NUMBER_MAP.get(code[2].lower())
        degree = MORPHEUS_DEGREE_MAP.get(code[8].lower())

        if _ACTIVE_TAG_TRACKER is not None:
            pos_pairs = [
                (f"pos:{code[0]}", pos),
                (f"person:{code[1]}", person),
                (f"num:{code[2]}", number),
                (f"tense:{code[3]}", tense),
                (f"mood:{code[4]}", mood),
                (f"voice:{code[5]}", voice),
                (f"gender:{code[6]}", gender),
                (f"case:{code[7]}", case),
                (f"degree:{code[8]}", degree),
            ]
            for raw_slot, mapped_val in pos_pairs:
                if mapped_val:
                    _ACTIVE_TAG_TRACKER.record_map("Diorisis/Morph (9-char)", raw_slot, mapped_val)
        for item in (case, person, number, gender, tense, voice, mood, degree):
            if item:
                tags.append(item)
    else:
        tokens = re.split(r"[\s,;()]+", code.lower())
        for tok in tokens:
            tok = tok.strip(".")
            if not tok or tok == "-":
                continue
            if tok in POS_NORMALIZE_MAP and tok not in ("part",):
                pos = POS_NORMALIZE_MAP[tok]
                continue

            sub_tokens = [tok] if tok in WORD_TAG_MAP else tok.split("/")
            for st in sub_tokens:
                st = st.strip(".")
                mapped = WORD_TAG_MAP.get(st)
                if mapped:
                    if _ACTIVE_TAG_TRACKER is not None:
                        _ACTIVE_TAG_TRACKER.record_map("Diorisis/Morph (text)", st, mapped)
                    for item in mapped.split(", "):
                        if item not in tags:
                            tags.append(item)

    if dialect_raw:
        for d_tok in re.split(r"[\s,;]+", dialect_raw.strip().lower()):
            d_mapped = WORD_TAG_MAP.get(d_tok)
            if d_mapped and d_mapped not in tags:
                tags.append(d_mapped)

    ordered = canonicalize_tags_list(tags)
    return pos, (", ".join(ordered) if ordered else None)


def _split_top_level_semicolons(text: str) -> list[str]:
    parts: list[str] = []
    buf: list[str] = []
    paren_depth = 0
    bracket_depth = 0

    for ch in text:
        if ch == "(":
            paren_depth += 1
        elif ch == ")" and paren_depth > 0:
            paren_depth -= 1
        elif ch == "[":
            bracket_depth += 1
        elif ch == "]" and bracket_depth > 0:
            bracket_depth -= 1

        if ch == ";" and paren_depth == 0 and bracket_depth == 0:
            seg = "".join(buf).strip()
            if seg:
                parts.append(seg)
            buf.clear()
        else:
            buf.append(ch)

    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def extract_lsj_grouped_defs(lsj_raw: str | None) -> list[str]:
    if not lsj_raw:
        return []

    defs: list[str] = []
    seen: set[str] = set()

    for raw_line in lsj_raw.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("⟪H⟫"):
            line = line[3:].strip()
        else:
            line = re.sub(r"^⟪S:\d+:[^⟫]*⟫\s*", "", line).strip()
        if not line:
            continue

        for seg in _split_top_level_semicolons(line):
            first_d = seg.find("⟪D⟫")
            if first_d == -1:
                continue

            start_pos = first_d
            prefix = seg[:first_d]
            clean_prefix = INNER_TAG_RE.sub("", prefix)
            m_conn = LEADING_EN_CONNECTOR_RE.search(clean_prefix)
            if m_conn:
                conn_txt = m_conn.group(1)
                if prefix.endswith(conn_txt):
                    start_pos = first_d - len(conn_txt)

            chunk = seg[start_pos:]
            chunk = LSJ_BIBL_BLOCK_RE.sub("", chunk)
            chunk = LSJ_QUOTE_BLOCK_RE.sub("", chunk)
            chunk = INNER_TAG_RE.sub("", chunk)

            chunk = WHITESPACE_RE.sub(" ", chunk)
            chunk = re.sub(r"\s+([,.;:!?)\]])", r"\1", chunk)
            chunk = re.sub(r"([(\[])\s+", r"\1", chunk)
            chunk = re.sub(r"\(\s*\)|\[\s*\]", "", chunk)
            chunk = re.sub(r"(?:\s*,\s*){2,}", ", ", chunk)
            cleaned = chunk.strip(",;:-— \t\r\n")

            if len(cleaned) < 2:
                continue
            if SHORT_GRAM_ABBREV_RE.match(cleaned.rstrip(".")):
                continue

            key = cleaned.lower()
            if key not in seen:
                seen.add(key)
                defs.append(cleaned)

    return defs


def _norm_gloss_for_match(text: str) -> str:
    s = re.sub(r"\([^)]*\)", " ", text.lower())
    s = re.sub(r"[^a-z0-9\s]", " ", s)
    return WHITESPACE_RE.sub(" ", s).strip()


def match_kaikki_ko_translations(
    parsed_senses_meta: list[dict[str, Any]],
    top_translations: list[Any],
) -> tuple[list[str | None], str | None, str | None]:
    n_senses = len(parsed_senses_meta)
    sense_ko_buckets: list[list[str]] = [[] for _ in range(n_senses)]
    all_ko_words: list[str] = []
    unmatched_ko: list[str] = []

    def add_unique(target_list: list[str], word: str) -> None:
        if word and word not in target_list:
            target_list.append(word)

    for idx, sm in enumerate(parsed_senses_meta):
        for w in sm.get("direct_ko") or []:
            add_unique(sense_ko_buckets[idx], w)
            add_unique(all_ko_words, w)

    norm_exact_map: dict[str, list[int]] = defaultdict(list)
    norm_sense_entries: list[tuple[int, str, set[str]]] = []

    for idx, sm in enumerate(parsed_senses_meta):
        candidates = list(sm.get("raw_glosses") or [])
        if sm.get("gloss_text"):
            candidates.append(sm["gloss_text"])
        for g in candidates:
            ng = _norm_gloss_for_match(g)
            if not ng:
                continue
            if idx not in norm_exact_map[ng]:
                norm_exact_map[ng].append(idx)
            tokens = {tok for tok in ng.split() if len(tok) >= 3}
            norm_sense_entries.append((idx, ng, tokens))

    for tr in top_translations:
        if not isinstance(tr, dict):
            continue
        if tr.get("code") != "ko" and tr.get("lang_code") != "ko":
            continue
        w = (tr.get("word") or "").strip()
        if not w:
            continue
        add_unique(all_ko_words, w)

        tr_sense = (tr.get("sense") or "").strip()
        matched_indices: list[int] = []

        if tr_sense and n_senses > 0:
            norm_tr = _norm_gloss_for_match(tr_sense)
            if norm_tr in norm_exact_map:
                matched_indices = list(norm_exact_map[norm_tr])
            elif len(norm_tr) >= 3:
                for idx, ng, _ in norm_sense_entries:
                    if norm_tr in ng or ng in norm_tr:
                        if idx not in matched_indices:
                            matched_indices.append(idx)

                if not matched_indices:
                    tr_tokens = {tok for tok in norm_tr.split() if len(tok) >= 3}
                    if tr_tokens:
                        best_idx = -1
                        best_score = 0.0
                        for idx, _, s_tokens in norm_sense_entries:
                            if not s_tokens:
                                continue
                            overlap = len(tr_tokens & s_tokens)
                            if overlap > 0:
                                score = overlap / max(len(tr_tokens), len(s_tokens))
                                if score >= 0.5 and score > best_score:
                                    best_score = score
                                    best_idx = idx
                        if best_idx >= 0:
                            matched_indices.append(best_idx)

        if not matched_indices and n_senses == 1 and not tr_sense:
            matched_indices = [0]

        if matched_indices:
            for idx in matched_indices:
                add_unique(sense_ko_buckets[idx], w)
        else:
            add_unique(unmatched_ko, w)

    per_sense_ko: list[str | None] = [
        (", ".join(bucket) if bucket else None) for bucket in sense_ko_buckets
    ]

    wikt_summary_parts: list[str] = []
    for bucket in sense_ko_buckets:
        if bucket:
            joined = ", ".join(bucket)
            if joined not in wikt_summary_parts:
                wikt_summary_parts.append(joined)
    for w in unmatched_ko:
        if all(w not in part for part in wikt_summary_parts):
            wikt_summary_parts.append(w)

    ko_wikt_val = "; ".join(wikt_summary_parts) if wikt_summary_parts else None
    ko_gloss_val = ", ".join(all_ko_words) if all_ko_words else None

    return per_sense_ko, ko_wikt_val, ko_gloss_val


DEGREE_GLOSS_RE = re.compile(
    r"\b(comparative|superlative)\s+degree\s+of\b", re.IGNORECASE
)


def detect_entry_degree(
    pos: str,
    entry_tags: list[str],
    parsed_senses_meta: list[dict[str, Any]],
    is_form_of: int,
) -> tuple[str | None, str | None]:
    if pos not in ("adj", "adv"):
        return None, None

    found_degrees: list[str] = []
    degree_of: str | None = None

    for t in entry_tags:
        tl = t.strip().lower()
        if tl in ("comparative", "superlative") and tl not in found_degrees:
            found_degrees.append(tl)

    for idx, sm in enumerate(parsed_senses_meta):
        stags = {t.strip().lower() for t in (sm.get("tags") or "").split(",") if t.strip()}
        deg_in_sense: str | None = None
        if "superlative" in stags:
            deg_in_sense = "superlative"
        elif "comparative" in stags:
            deg_in_sense = "comparative"
        else:
            m = DEGREE_GLOSS_RE.search(sm.get("gloss_text") or "")
            if m:
                deg_in_sense = m.group(1).lower()

        if deg_in_sense:
            if is_form_of == 1 or idx == 0 or "form-of" in stags:
                if deg_in_sense not in found_degrees:
                    found_degrees.append(deg_in_sense)
                if not degree_of and sm.get("form_of_lemma"):
                    degree_of = sm["form_of_lemma"]

    if len(found_degrees) == 1:
        return found_degrees[0], degree_of
    return None, None


def extract_grammar_info(
    headword: str,
    pos: str,
    entry_tags: list[str],
    head_templates: list[dict],
    clean_forms: list[tuple[str, list[str]]],
    degree: str | None = None,
    degree_of: str | None = None,
    parsed_senses_meta: list[dict[str, Any]] | None = None,
) -> str | None:
    norm_entry_tags = canonicalize_tags_list(entry_tags, source="Kaikki (entries)")
    tag_set = set(norm_entry_tags)
    expansion = ""
    if head_templates and isinstance(head_templates[0], dict):
        expansion = head_templates[0].get("expansion") or ""

    info: dict = {}

    if degree:
        info["degree"] = degree
        if degree_of and make_search_key(degree_of) != make_search_key(headword):
            info["degree_of"] = degree_of

    dialects = [t for t in norm_entry_tags if t in DIALECT_TAGS]
    if not dialects and parsed_senses_meta:
        per_sense_dialects = []
        for sm in parsed_senses_meta:
            s_toks = [t.strip() for t in (sm.get("tags") or "").split(",") if t.strip()]
            s_dials = {t for t in s_toks if t in DIALECT_TAGS}
            per_sense_dialects.append(s_dials)
        if per_sense_dialects and all(per_sense_dialects):
            common_dials = set.intersection(*per_sense_dialects)
            if common_dials:
                dialects = sorted(common_dials)
    if dialects:
        info["dialects"] = list(dict.fromkeys(dialects))

    genders = []
    if "common" in tag_set or ("masculine" in tag_set and "feminine" in tag_set):
        genders.append("common (m./f.)")
    else:
        for g in ("masculine", "feminine", "neuter"):
            if g in tag_set:
                genders.append(g)

    if not genders and pos in ("noun", "name") and expansion:
        if re.search(r"\bm\b", expansion) and re.search(r"\bf\b", expansion):
            genders.append("common (m./f.)")
        elif re.search(r"\bm\b", expansion):
            genders.append("masculine")
        elif re.search(r"\bf\b", expansion):
            genders.append("feminine")
        elif re.search(r"\bn\b", expansion):
            genders.append("neuter")

    is_plural_tantum = "plural" in tag_set and "singular" not in tag_set
    if genders:
        info["gender"] = ", ".join(genders)
        g0 = genders[0]
        if is_plural_tantum:
            art_map = {
                "masculine": "οἱ (pl.)",
                "feminine": "αἱ (pl.)",
                "neuter": "τά (pl.)",
                "common (m./f.)": "οἱ / αἱ (pl.)",
            }
        else:
            art_map = {
                "masculine": "ὁ",
                "feminine": "ἡ",
                "neuter": "τό",
                "common (m./f.)": "ὁ / ἡ",
            }
        if g0 in art_map:
            info["article"] = art_map[g0]

    sense_decl_tags: set[str] = set()
    if parsed_senses_meta:
        for sm in parsed_senses_meta:
            for tok in (sm.get("tags") or "").split(","):
                t_clean = tok.strip().lower()
                if t_clean in ("first-declension", "second-declension", "third-declension", "indeclinable", "irregular"):
                    sense_decl_tags.add(t_clean)

    decl = None
    lower_exp = expansion.lower()
    if "first-declension" in tag_set or "first declension" in lower_exp or "first-declension" in sense_decl_tags:
        decl = "1st declension"
    elif "second-declension" in tag_set or "second declension" in lower_exp or "second-declension" in sense_decl_tags:
        decl = "2nd declension"
    elif "third-declension" in tag_set or "third declension" in lower_exp or "third-declension" in sense_decl_tags:
        decl = "3rd declension"
    elif "indeclinable" in tag_set or "indeclinable" in lower_exp or "indeclinable" in sense_decl_tags:
        decl = "indeclinable"
    elif "irregular" in tag_set or "irregular" in lower_exp or "irregular" in sense_decl_tags:
        decl = "irregular"
    if decl:
        info["decl"] = decl

    if pos in ("noun", "name"):
        target_num = "plural" if is_plural_tantum else "singular"
        for f_text, f_tags in clean_forms:
            ft = set(f_tags)
            if "genitive" in ft and target_num in ft and "dual" not in ft:
                info["genitive"] = f_text
                break

    if pos == "adj":
        fem_nom = None
        neut_nom = None
        for f_text, f_tags in clean_forms:
            ft = set(f_tags)
            if "nominative" in ft and "singular" in ft and not (ft & {"comparative", "superlative"}):
                if "feminine" in ft and not fem_nom:
                    fem_nom = f_text
                if "neuter" in ft and not neut_nom:
                    neut_nom = f_text
        adj_parts = []
        if fem_nom and fem_nom != headword:
            adj_parts.append(f"fem. {fem_nom}")
        if neut_nom and neut_nom != headword:
            adj_parts.append(f"neut. {neut_nom}")
        if adj_parts:
            info["adj_forms"] = ", ".join(adj_parts)

    if pos in ("adj", "adv") and not degree:
        oblique_or_non_lemma = {
            "genitive", "dative", "accusative", "vocative",
            "plural", "dual", "feminine", "neuter",
        }
        comp_forms: list[str] = []
        superl_forms: list[str] = []
        hw_sk = make_search_key(headword)
        for f_text, f_tags in clean_forms:
            if make_search_key(f_text) == hw_sk:
                continue
            ft = set(f_tags)
            if pos == "adj" and (ft & oblique_or_non_lemma):
                continue
            if "comparative" in ft and f_text not in comp_forms:
                comp_forms.append(f_text)
            if "superlative" in ft and f_text not in superl_forms:
                superl_forms.append(f_text)
        if comp_forms:
            info["comparative"] = comp_forms[:3]
        if superl_forms:
            info["superlative"] = superl_forms[:3]

    if pos == "verb":
        vt = [t for t in norm_entry_tags if t in VOICE_TRANS_TAGS]
        if parsed_senses_meta:
            for sm in parsed_senses_meta:
                for tok in (sm.get("tags") or "").split(","):
                    t_clean = tok.strip()
                    if t_clean in VOICE_TRANS_TAGS and t_clean not in vt:
                        vt.append(t_clean)
        if vt:
            info["voice_trans"] = list(dict.fromkeys(vt))

        def find_pp(tense: str, voices: tuple[str, ...]) -> str | None:
            for v in voices:
                for f_text, f_tags in clean_forms:
                    ft = set(f_tags)
                    if (
                        tense in ft
                        and v in ft
                        and "indicative" in ft
                        and "first-person" in ft
                        and "singular" in ft
                    ):
                        return f_text
            return None

        pps = []
        fut = find_pp("future", ("active", "middle"))
        if fut:
            pps.append(f"fut. {fut}")
        aor = find_pp("aorist", ("active", "middle"))
        if aor:
            pps.append(f"aor. {aor}")
        perf_act = find_pp("perfect", ("active",))
        if perf_act:
            pps.append(f"pf. {perf_act}")
        perf_mp = find_pp("perfect", ("mediopassive", "middle", "passive"))
        if perf_mp and perf_mp != perf_act:
            pps.append(f"pf. mp. {perf_mp}")
        aor_pass = find_pp("aorist", ("passive",))
        if aor_pass and aor_pass != aor:
            pps.append(f"aor. pass. {aor_pass}")
        if pps:
            info["principal_parts"] = pps

    return json.dumps(info, ensure_ascii=False) if info else None


def init_db(conn: sqlite3.Connection) -> None:
    cur = conn.cursor()
    cur.executescript(
        """
        PRAGMA journal_mode = OFF;
        PRAGMA synchronous = OFF;
        PRAGMA locking_mode = EXCLUSIVE;
        PRAGMA temp_store = MEMORY;
        PRAGMA cache_size = -262144;

        DROP TABLE IF EXISTS forms;
        DROP TABLE IF EXISTS senses;
        DROP TABLE IF EXISTS entries;

        CREATE TABLE entries (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            headword TEXT NOT NULL,
            headword_raw TEXT NOT NULL,
            search_key TEXT NOT NULL,
            pos TEXT NOT NULL,
            grammar_json TEXT,
            etymology TEXT,
            lsj_defs TEXT,
            is_form_of INTEGER NOT NULL DEFAULT 0,
            ko_gloss TEXT,
            ko_lsj TEXT,
            ko_wikt TEXT,
            user_note TEXT
        );

        CREATE TABLE senses (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            entry_id INTEGER NOT NULL,
            sense_order INTEGER NOT NULL,
            gloss TEXT NOT NULL,
            ko_gloss TEXT,
            tags TEXT,
            topics TEXT,
            example_grc TEXT,
            example_eng TEXT,
            examples_json TEXT,
            form_of_lemma TEXT,
            FOREIGN KEY (entry_id) REFERENCES entries(id) ON DELETE CASCADE
        );

        CREATE TABLE forms (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            entry_id INTEGER NOT NULL,
            form TEXT NOT NULL,
            form_raw TEXT NOT NULL,
            search_key TEXT NOT NULL,
            tags TEXT,
            FOREIGN KEY (entry_id) REFERENCES entries(id) ON DELETE CASCADE
        );
        """
    )
    conn.commit()


def ensure_lexicon_columns(conn: sqlite3.Connection) -> list[str]:
    cur = conn.cursor()
    cur.execute("PRAGMA table_info(entries)")
    cols = {row[1] for row in cur.fetchall()}
    added: list[str] = []
    for col_name in ("ko_gloss", "ko_lsj", "ko_wikt", "user_note"):
        if col_name not in cols:
            cur.execute(f"ALTER TABLE entries ADD COLUMN {col_name} TEXT")
            added.append(f"entries.{col_name}")

    cur.execute("PRAGMA table_info(senses)")
    sense_cols = {row[1] for row in cur.fetchall()}
    if "ko_gloss" not in sense_cols:
        cur.execute("ALTER TABLE senses ADD COLUMN ko_gloss TEXT")
        added.append("senses.ko_gloss")
    if "examples_json" not in sense_cols:
        cur.execute("ALTER TABLE senses ADD COLUMN examples_json TEXT")
        added.append("senses.examples_json")

    if added:
        conn.commit()
    return added


def _active_candidate_keys(mp_headword: str) -> list[str]:
    sk = make_search_key(mp_headword)
    candidates: list[str] = []

    def add(cand: str) -> None:
        if cand and cand not in candidates:
            candidates.append(cand)

    if sk.endswith("ομαι"):
        candidates.append(sk[:-4] + "ω")

    if sk.endswith("νυμαι"):
        add(sk[:-3] + "μι")
    elif sk.endswith("αμαι"):
        stem = sk[:-4]
        add(stem + "ημι")
        add(stem + "αω")
    elif sk.endswith("εμαι"):
        stem = sk[:-4]
        add(stem + "ημι")
        add(stem + "εω")
    elif sk.endswith("υμαι"):
        add(sk[:-3] + "μι")
    elif sk.endswith("μαι"):
        add(sk[:-3] + "μι")

    return candidates


def _extract_mediopassive_lsj(active_hw: str, full_lsj: str) -> tuple[str, bool]:
    blocks = [b.strip() for b in full_lsj.split("\n\n") if b.strip()]
    matched_sections: list[str] = []

    for block in blocks:
        lines = block.splitlines()
        split_idx: int | None = None
        for i, line in enumerate(lines):
            if line.startswith("⟪H⟫"):
                continue
            if MP_SECTION_RE.search(line):
                split_idx = i
                break

        if split_idx is not None:
            sub = "\n".join(lines[split_idx:]).strip()
            if sub:
                matched_sections.append(sub)

    if matched_sections:
        header = f"⟪H⟫[LSJ: {active_hw} 항목의 중간·수동태(Med./Pass.) 분기 연결]"
        return header + "\n" + "\n\n".join(matched_sections), True

    header = f"⟪H⟫[LSJ: 능동태 표제어 {active_hw} 항목 참조]"
    return header + "\n" + full_lsj.strip(), False


def link_mediopassive_lsj(
    conn: sqlite3.Connection,
    log_path: Path | None = None,
) -> tuple[int, int]:
    cur = conn.cursor()
    cur.execute(
        """
        SELECT id, headword, pos, lsj_defs
        FROM entries
        WHERE is_form_of = 0
          AND lsj_defs IS NOT NULL
          AND TRIM(lsj_defs) != ''
        ORDER BY id ASC
        """
    )
    active_by_key: dict[str, list[tuple[int, str, str, str]]] = defaultdict(list)
    for eid, hw, pos, lsj_defs in cur.fetchall():
        active_by_key[make_search_key(hw)].append((eid, hw, pos, lsj_defs))

    cur.execute(
        """
        SELECT id, headword, pos
        FROM entries
        WHERE is_form_of = 0
          AND (lsj_defs IS NULL OR TRIM(lsj_defs) = '')
        ORDER BY id ASC
        """
    )
    missing_rows = cur.fetchall()

    linked_total = 0
    mp_extracted_total = 0
    mp_branch_records: list[dict] = []
    active_copy_records: list[dict] = []
    updates: list[tuple[str, int]] = []

    for eid, hw, pos in missing_rows:
        sk = make_search_key(hw)
        if not sk.endswith("μαι"):
            continue
        if pos not in ("verb", "part", "participle"):
            continue

        matched_active = None
        for ck in _active_candidate_keys(hw):
            rows = active_by_key.get(ck, [])
            if not rows:
                continue
            verb_rows = [r for r in rows if r[2] == "verb"]
            matched_active = verb_rows[0] if verb_rows else rows[0]
            break

        if not matched_active:
            continue

        act_id, act_hw, act_pos, act_lsj = matched_active
        linked_lsj, has_mp_branch = _extract_mediopassive_lsj(act_hw, act_lsj)
        updates.append((linked_lsj, eid))
        linked_total += 1

        record = {
            "entry_id": eid,
            "headword": hw,
            "pos": pos,
            "source_active_id": act_id,
            "source_active_headword": act_hw,
            "source_active_pos": act_pos,
            "mode": "mp_branch_extracted" if has_mp_branch else "active_full_copied",
        }
        if has_mp_branch:
            mp_extracted_total += 1
            mp_branch_records.append(record)
        else:
            active_copy_records.append(record)

    if updates:
        cur.executemany("UPDATE entries SET lsj_defs = ? WHERE id = ?", updates)
    conn.commit()

    if log_path is not None:
        log_payload = {
            "generated_at": datetime.now(timezone.utc).isoformat(),
            "summary": {
                "total_linked": linked_total,
                "mp_branch_extracted_count": len(mp_branch_records),
                "active_full_copied_count": len(active_copy_records),
            },
            "mp_branch_extracted": mp_branch_records,
            "active_full_copied": active_copy_records,
        }
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text(
            json.dumps(log_payload, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        print(f"Saved mediopassive LSJ link log -> {log_path}")

    return (linked_total, mp_extracted_total)


def _split_core_slots(tag_set: frozenset[str] | set[str]) -> dict[int, set[str]]:
    slots: dict[int, set[str]] = defaultdict(set)
    for tok in tag_set:
        slot = TAG_TO_CORE_SLOT.get(tok)
        if slot is not None:
            slots[slot].add(tok)
    return slots


def _are_core_slots_compatible(
    slots_a: dict[int, set[str]],
    slots_b: dict[int, set[str]],
) -> bool:
    for slot in CORE_MORPH_SLOTS:
        ca = slots_a.get(slot)
        cb = slots_b.get(slot)
        if ca and cb and not (ca <= cb or cb <= ca):
            return False
    return True


def create_indexes_and_merge_forms(conn: sqlite3.Connection, batch_size: int = 25000) -> tuple[int, int]:
    """
    영구 인덱스를 생성한 뒤, 동일 (entry_id, form) 내에서
    핵심 문법 슬롯(격·인칭·수·성·시제·태·법·비교급)이 충돌하지 않는 복수 출처 행을
    합집합으로 병합(중복 태그는 1회만 유지, 고유 태그는 모두 보존)하고 중복 행을 삭제합니다.
    (이오타 하기 χώρα/χώρᾳ 및 고유 악센트 위치 차이 παιδεῦσαι/παίδευσαι 등은 별도 유지)
    """
    print("Creating permanent indexes...")
    cur = conn.cursor()
    cur.executescript(
        """
        CREATE INDEX idx_entries_headword ON entries(headword);
        CREATE INDEX idx_entries_search_key ON entries(search_key);
        CREATE INDEX idx_senses_entry_id ON senses(entry_id);
        CREATE INDEX idx_forms_entry_id ON forms(entry_id);
        CREATE INDEX idx_forms_form ON forms(form);
        CREATE INDEX idx_forms_search_key ON forms(search_key);
        """
    )
    conn.commit()

    print("Merging compatible grammatical metadata & pruning redundant form rows...")
    read_cur = conn.cursor()
    read_cur.execute(
        "SELECT id, entry_id, form, tags FROM forms ORDER BY entry_id ASC, form ASC, id ASC"
    )

    to_delete: list[tuple[int]] = []
    to_update: list[tuple[str | None, int]] = []
    deleted_total = 0
    enriched_total = 0

    cur_key: tuple[int, str] | None = None
    group_rows: list[tuple[int, frozenset[str], str | None]] = []

    def flush_group(rows: list[tuple[int, frozenset[str], str | None]]) -> None:
        if len(rows) <= 1:
            return
        # 태그 개수가 많고 먼저 적재된(Kaikki 기본형 우선) 행을 기준(anchor)으로 삼음
        sorted_rows = sorted(rows, key=lambda r: (-len(r[1]), r[0]))
        merged_buckets: list[list[Any]] = []  # [keep_id, merged_tag_set, orig_tags_str, core_slots]

        for row_id, t_set, orig_tags in sorted_rows:
            r_slots = _split_core_slots(t_set)
            target_bucket = None
            for bucket in merged_buckets:
                if _are_core_slots_compatible(bucket[3], r_slots):
                    target_bucket = bucket
                    break

            if target_bucket is not None:
                target_bucket[1].update(t_set)
                target_bucket[3] = _split_core_slots(target_bucket[1])
                to_delete.append((row_id,))
            else:
                merged_buckets.append([row_id, set(t_set), orig_tags, r_slots])

        for keep_id, final_set, orig_tags, _ in merged_buckets:
            merged_str = canonicalize_tags_str(", ".join(final_set)) if final_set else None
            if merged_str != orig_tags:
                to_update.append((merged_str, keep_id))

    while True:
        chunk = read_cur.fetchmany(100000)
        if not chunk:
            break
        for fid, eid, form, tags in chunk:
            key = (eid, form)
            t_set = frozenset(t.strip() for t in (tags or "").split(",") if t.strip())
            if cur_key is None:
                cur_key = key
                group_rows = [(fid, t_set, tags)]
            elif key == cur_key:
                group_rows.append((fid, t_set, tags))
            else:
                flush_group(group_rows)
                cur_key = key
                group_rows = [(fid, t_set, tags)]

            if len(to_delete) >= batch_size:
                cur.executemany("DELETE FROM forms WHERE id = ?", to_delete)
                deleted_total += len(to_delete)
                to_delete.clear()
            if len(to_update) >= batch_size:
                cur.executemany("UPDATE forms SET tags = ? WHERE id = ?", to_update)
                enriched_total += len(to_update)
                to_update.clear()

    if group_rows:
        flush_group(group_rows)

    if to_delete:
        cur.executemany("DELETE FROM forms WHERE id = ?", to_delete)
        deleted_total += len(to_delete)
        to_delete.clear()
    if to_update:
        cur.executemany("UPDATE forms SET tags = ? WHERE id = ?", to_update)
        enriched_total += len(to_update)
        to_update.clear()

    conn.commit()
    print(
        f"Form metadata merge complete: merged/removed {deleted_total:,} duplicate rows, "
        f"enriched {enriched_total:,} surviving rows."
    )

    cur.execute("ANALYZE")
    conn.commit()
    if deleted_total > 50000:
        print("Running VACUUM to reclaim freed space...")
        conn.execute("VACUUM")

    cur.executescript(
        """
        PRAGMA locking_mode = NORMAL;
        PRAGMA journal_mode = WAL;
        PRAGMA synchronous = NORMAL;
        """
    )
    conn.commit()
    return deleted_total, enriched_total


def open_text_file(path: Path):
    if path.suffix.lower() == ".gz":
        return gzip.open(path, "rt", encoding="utf-8", errors="replace")
    return path.open("r", encoding="utf-8", errors="replace")



PLATO_CORPUS_RE = re.compile(r"(?:^|[^0-9a-zA-Z])(?:plato|tlg0059|0059)(?:[^0-9a-zA-Z]|$)", re.IGNORECASE)
HOMER_CORPUS_RE = re.compile(r"(?:^|[^0-9a-zA-Z])(?:homer|iliad|odyssey|tlg0012|0012)(?:[^0-9a-zA-Z]|$)", re.IGNORECASE)


def _detect_corpus_priority(source_label_str: str) -> int:
    """1: Plato, 2: Homer, 3: 기타 작가/출처."""
    if PLATO_CORPUS_RE.search(source_label_str):
        return 1
    if HOMER_CORPUS_RE.search(source_label_str):
        return 2
    return 3

# ==============================================================================
# LSJ Top-Down TEI XML Parser (중간 그리스어 완전 추출 + 계층 정규화)
# ==============================================================================

def _classify_sense_rank(n_val: str, level_attr: str) -> int:
    if n_val:
        if len(n_val) == 1 and "A" <= n_val <= "Z" and n_val not in ("I", "V", "X"):
            return 1
        if ROMAN_NUM_RE.match(n_val):
            return 1 if n_val in ("I", "V", "X") and level_attr == "1" else 2
        if n_val.isdigit():
            return 3
        return 4
    if level_attr.isdigit():
        return max(1, min(4, int(level_attr)))
    return 1


def _clean_inline_spaces(s: str) -> str:
    s = WHITESPACE_RE.sub(" ", s)
    s = re.sub(r"\s+([,.;:!?)\]])", r"\1", s)
    s = re.sub(r"([(\[])\s+", r"\1", s)
    return s


def _collect_inline_text(node: ET.Element, in_greek: bool = False) -> str:
    tag = node.tag.split("}")[-1]
    lang = (
        node.attrib.get("{http://www.w3.org/XML/1998/namespace}lang")
        or node.attrib.get("lang")
        or ""
    ).lower()

    is_explicit_non_greek = lang in ("la", "latin", "en", "eng", "fr", "de")
    is_greek_element = (
        lang in ("greek", "grc")
        or tag in ("orth", "quote", "mentioned")
        or (tag == "foreign" and not is_explicit_non_greek)
    )
    node_is_greek = (in_greek or is_greek_element) and not is_explicit_non_greek

    def conv(txt: str | None, grk: bool) -> str:
        if not txt:
            return ""
        flat = WHITESPACE_RE.sub(" ", txt)
        if grk and LATIN_RE.search(flat):
            return clean_greek_text(beta_to_unicode(flat))
        return clean_greek_text(flat) if grk else flat

    parts: list[str] = []
    if node.text:
        parts.append(conv(node.text, node_is_greek))

    for child in node:
        ctag = child.tag.split("}")[-1]
        if ctag == "sense":
            continue
        parts.append(_collect_inline_text(child, node_is_greek))
        if child.tail:
            parts.append(conv(child.tail, node_is_greek))

    inner = _clean_inline_spaces("".join(parts))
    stripped = inner.strip()
    if not stripped:
        return inner

    is_def_tag = (
        tag == "tr"
        or (tag == "hi" and (node.attrib.get("rend") or "").lower() in ("ital", "italic"))
    )
    if is_def_tag and not node_is_greek:
        clean_check = stripped.rstrip(",;:").strip()
        if LSJ_GRAM_ABBREV_RE.match(clean_check) or len(clean_check) <= 2:
            return inner
        return f"⟪D⟫{stripped}⟪/D⟫"

    if tag == "bibl":
        return f"⟪B⟫{stripped}⟪/B⟫"

    if not in_greek and node_is_greek and tag in ("orth", "quote", "foreign", "mentioned"):
        return f"⟪G⟫{stripped}⟪/G⟫"

    return inner


def _walk_lsj_entry(entry_elem: ET.Element) -> str:
    raw_sections: list[tuple[str, int, str, str]] = []
    header_buf: list[str] = []
    skipped_primary_orth = False

    def flush_header() -> None:
        txt = _clean_inline_spaces("".join(header_buf)).lstrip(",;: ").strip()
        header_buf.clear()
        if txt and len(txt) > 2:
            raw_sections.append(("H", 0, "", txt))

    def process_sense(sense_el: ET.Element, fallback_rank: int) -> None:
        lvl = (sense_el.attrib.get("n") or "").strip()
        level_attr = (sense_el.attrib.get("level") or "").strip()
        rank = _classify_sense_rank(lvl, level_attr) if (lvl or level_attr) else fallback_rank

        own_buf: list[str] = []
        if sense_el.text:
            own_buf.append(WHITESPACE_RE.sub(" ", sense_el.text))

        child_senses: list[ET.Element] = []
        for ch in sense_el:
            ctag = ch.tag.split("}")[-1]
            if ctag == "sense":
                child_senses.append(ch)
                if ch.tail:
                    own_buf.append(WHITESPACE_RE.sub(" ", ch.tail))
            else:
                own_buf.append(_collect_inline_text(ch, False))
                if ch.tail:
                    own_buf.append(WHITESPACE_RE.sub(" ", ch.tail))

        own_txt = _clean_inline_spaces("".join(own_buf)).lstrip(",;: ").strip()
        if own_txt or lvl:
            raw_sections.append(("S", rank, lvl, own_txt))

        for sub in child_senses:
            process_sense(sub, min(4, rank + 1))

    if entry_elem.text:
        header_buf.append(WHITESPACE_RE.sub(" ", entry_elem.text))

    for child in entry_elem:
        ctag = child.tag.split("}")[-1]
        if ctag == "orth" and not skipped_primary_orth:
            skipped_primary_orth = True
            if child.tail:
                header_buf.append(WHITESPACE_RE.sub(" ", child.tail))
            continue

        if ctag == "sense":
            flush_header()
            process_sense(child, 1)
            if child.tail:
                t = _clean_inline_spaces(child.tail).lstrip(",;: ").strip()
                if t:
                    raw_sections.append(("S", 1, "", t))
        else:
            header_buf.append(_collect_inline_text(child, False))
            if child.tail:
                header_buf.append(WHITESPACE_RE.sub(" ", child.tail))

    flush_header()

    sense_ranks = [rank for kind, rank, _, _ in raw_sections if kind == "S" and rank > 0]
    min_rank = min(sense_ranks) if sense_ranks else 1
    rank_shift = max(0, min_rank - 1)

    formatted_lines: list[str] = []
    for kind, rank, lvl, txt in raw_sections:
        if kind == "H":
            formatted_lines.append(f"⟪H⟫{txt}")
        else:
            norm_depth = max(1, min(4, rank - rank_shift))
            formatted_lines.append(f"⟪S:{norm_depth}:{lvl}⟫ {txt}".strip())

    return "\n".join(formatted_lines)


def _iter_lsj_xml_stream(file_obj):
    context = ET.iterparse(file_obj, events=("end",))
    for _, elem in context:
        tag = elem.tag.split("}")[-1]
        if tag not in ("entryFree", "entry"):
            continue

        key_raw = (elem.attrib.get("key") or "").strip()
        orth_el = elem.find(".//{*}orth")
        if orth_el is None:
            orth_el = elem.find(".//orth")

        orth_text = "".join(orth_el.itertext()).strip() if orth_el is not None else ""
        hw_clean = clean_lsj_headword(orth_text) if orth_text else ""
        if not is_valid_greek_token(hw_clean) and key_raw:
            hw_clean = clean_lsj_headword(key_raw)

        if not is_valid_greek_token(hw_clean):
            elem.clear()
            continue

        gr_info: dict = {}
        gen_el = elem.find(".//{*}gen")
        if gen_el is None:
            gen_el = elem.find(".//gen")
        pos_inferred = infer_pos_from_headword(hw_clean)

        if gen_el is not None and gen_el.text:
            g_raw = gen_el.text.strip()
            g_txt = g_raw.lower()
            if "ὁ" in g_txt and "ἡ" in g_txt:
                gr_info["gender"] = "common (m./f.)"
                gr_info["article"] = "ὁ / ἡ"
                pos_inferred = "noun"
            elif "ὁ" in g_txt or g_txt.startswith("m"):
                gr_info["gender"] = "masculine"
                gr_info["article"] = "ὁ"
                pos_inferred = "noun"
            elif "ἡ" in g_txt or g_txt.startswith("f"):
                gr_info["gender"] = "feminine"
                gr_info["article"] = "ἡ"
                pos_inferred = "noun"
            elif "τό" in g_txt or g_txt.startswith("n"):
                gr_info["gender"] = "neuter"
                gr_info["article"] = "τό"
                pos_inferred = "noun"
            if _ACTIVE_TAG_TRACKER is not None and gr_info.get("gender"):
                _ACTIVE_TAG_TRACKER.record_lsj_gen(
                    g_raw,
                    f"pos=noun, gender={gr_info['gender']}, article={gr_info['article']}",
                )

        lsj_text = _walk_lsj_entry(elem)
        if lsj_text:
            yield hw_clean, pos_inferred, gr_info, lsj_text

        elem.clear()


def iter_lsj_records(path: Path):
    if path.is_dir():
        xml_files = sorted(
            p for p in path.rglob("*.xml")
            if p.is_file() and not p.name.startswith(".") and "lsj" in p.name.lower()
        )
        if not xml_files:
            xml_files = sorted(
                p for p in path.rglob("*.xml")
                if p.is_file() and not p.name.startswith(".")
            )
        print(f"Found {len(xml_files)} LSJ XML file(s) in directory: {path}")
        for xf in xml_files:
            print(f"  Parsing LSJ XML: {xf.name}...")
            with xf.open("rb") as f:
                yield from _iter_lsj_xml_stream(f)
        return

    name_lower = path.name.lower()
    if name_lower.endswith(".zip"):
        with zipfile.ZipFile(path, "r") as zf:
            members = sorted(
                m for m in zf.namelist()
                if not m.endswith("/")
                and "__MACOSX" not in m
                and not Path(m).name.startswith(".")
                and Path(m).suffix.lower() == ".xml"
                and "lsj" in Path(m).name.lower()
            )
            if not members:
                members = sorted(
                    m for m in zf.namelist()
                    if not m.endswith("/")
                    and "__MACOSX" not in m
                    and not Path(m).name.startswith(".")
                    and Path(m).suffix.lower() == ".xml"
                )
            print(f"Found {len(members)} LSJ XML file(s) inside ZIP: {path.name}")
            for member in members:
                print(f"  Parsing LSJ ZIP entry: {Path(member).name}...")
                with zf.open(member, "r") as f:
                    yield from _iter_lsj_xml_stream(f)
        return

    if ".xml" in name_lower:
        print(f"Parsing LSJ XML: {path.name}...")
        with path.open("rb") as f:
            yield from _iter_lsj_xml_stream(f)


def merge_lsj_files(conn: sqlite3.Connection, lsj_paths: list[Path], next_entry_id: list[int]) -> int:
    cur = conn.cursor()
    print("Building lemma index for LSJ merge...")

    exact_by_hw_pos: dict[tuple[str, str], int] = {}
    exact_by_hw: dict[str, list[tuple[int, str]]] = defaultdict(list)
    by_skey_pos: dict[tuple[str, str], int] = {}
    by_skey: dict[str, list[tuple[int, str]]] = defaultdict(list)
    existing_lsj_by_id: dict[int, str] = {}
    existing_pos_by_id: dict[int, str] = {}
    existing_gr_by_id: dict[int, dict[str, Any]] = {}
    updated_pos_by_id: dict[int, str] = {}
    updated_gr_by_id: dict[int, str] = {}

    cur.execute(
        """
        SELECT id, headword, search_key, pos, grammar_json
        FROM entries
        ORDER BY is_form_of ASC, id ASC
        """
    )
    for eid, hw, skey, pos, g_json in cur.fetchall():
        existing_pos_by_id[eid] = pos
        if g_json:
            try:
                existing_gr_by_id[eid] = json.loads(g_json)
            except Exception:
                existing_gr_by_id[eid] = {}
        else:
            existing_gr_by_id[eid] = {}

        if (hw, pos) not in exact_by_hw_pos:
            exact_by_hw_pos[(hw, pos)] = eid
        exact_by_hw[hw].append((eid, pos))

        if (skey, pos) not in by_skey_pos:
            by_skey_pos[(skey, pos)] = eid
        by_skey[skey].append((eid, pos))

    def lookup_single(cand: str, pos: str) -> int | None:
        if pos != "unknown" and (cand, pos) in exact_by_hw_pos:
            return exact_by_hw_pos[(cand, pos)]
        if cand in exact_by_hw:
            return exact_by_hw[cand][0][0]
        skey = make_search_key(cand)
        if pos != "unknown" and (skey, pos) in by_skey_pos:
            return by_skey_pos[(skey, pos)]
        if skey in by_skey:
            return by_skey[skey][0][0]
        return None

    def lookup_entry(hw: str, pos: str) -> int | None:
        for cand in generate_lemma_variants(hw, pos):
            eid = lookup_single(cand, pos)
            if eid is not None:
                return eid
        return None

    updated_count = 0
    created_count = 0
    new_entries_batch: list[tuple[int, str, str, str, str, str | None, str]] = []
    new_senses_batch: list[tuple[int, str]] = []

    for l_path in lsj_paths:
        if not l_path.exists():
            print(f"[Warning] LSJ path not found, skipping: {l_path}")
            continue

        for hw_clean, pos_inferred, gr_info, lsj_text in iter_lsj_records(l_path):
            eid = lookup_entry(hw_clean, pos_inferred)
            if eid is not None:
                if eid in existing_lsj_by_id:
                    if lsj_text not in existing_lsj_by_id[eid]:
                        existing_lsj_by_id[eid] += "\n\n" + lsj_text
                else:
                    existing_lsj_by_id[eid] = lsj_text
                    updated_count += 1

                if existing_pos_by_id.get(eid) == "unknown" and pos_inferred != "unknown":
                    existing_pos_by_id[eid] = pos_inferred
                    updated_pos_by_id[eid] = pos_inferred

                if gr_info:
                    cur_gr = existing_gr_by_id.setdefault(eid, {})
                    gr_changed = False
                    for gk, gv in gr_info.items():
                        if gv and not cur_gr.get(gk):
                            cur_gr[gk] = gv
                            gr_changed = True
                    if gr_changed:
                        updated_gr_by_id[eid] = json.dumps(cur_gr, ensure_ascii=False)
            else:
                new_eid = next_entry_id[0]
                next_entry_id[0] += 1
                skey = make_search_key(hw_clean)
                g_json = json.dumps(gr_info, ensure_ascii=False) if gr_info else None
                new_entries_batch.append((new_eid, hw_clean, hw_clean, skey, pos_inferred, g_json, lsj_text))

                clean_first = re.sub(r"⟪/?[^⟫]+⟫", "", lsj_text.splitlines()[0]).strip()[:220]
                new_senses_batch.append((new_eid, clean_first))

                exact_by_hw_pos[(hw_clean, pos_inferred)] = new_eid
                exact_by_hw[hw_clean].append((new_eid, pos_inferred))
                by_skey_pos[(skey, pos_inferred)] = new_eid
                by_skey[skey].append((new_eid, pos_inferred))
                existing_lsj_by_id[new_eid] = lsj_text
                created_count += 1

    if new_entries_batch:
        cur.executemany(
            """
            INSERT INTO entries (id, headword, headword_raw, search_key, pos, grammar_json, lsj_defs, is_form_of)
            VALUES (?, ?, ?, ?, ?, ?, ?, 0)
            """,
            new_entries_batch,
        )
    if new_senses_batch:
        cur.executemany(
            """
            INSERT INTO senses (entry_id, sense_order, gloss, tags)
            VALUES (?, 1, ?, 'LSJ')
            """,
            new_senses_batch,
        )
    if existing_lsj_by_id:
        cur.executemany(
            "UPDATE entries SET lsj_defs = ? WHERE id = ?",
            [(txt, eid) for eid, txt in existing_lsj_by_id.items()],
        )
    if updated_pos_by_id:
        cur.executemany(
            "UPDATE entries SET pos = ? WHERE id = ?",
            [(pos_v, eid) for eid, pos_v in updated_pos_by_id.items()],
        )
    if updated_gr_by_id:
        cur.executemany(
            "UPDATE entries SET grammar_json = ? WHERE id = ?",
            [(gr_v, eid) for eid, gr_v in updated_gr_by_id.items()],
        )
    conn.commit()

    print(
        f"LSJ merge complete: enriched {updated_count:,} Kaikki entries and "
        f"created {created_count:,} new LSJ entries."
    )
    return created_count


# ==============================================================================
# Korean Wiktionary Merger (N+1 제거)
# ==============================================================================

def merge_korean_kaikki(conn: sqlite3.Connection, ko_paths: list[Path]) -> int:
    cur = conn.cursor()
    cur.execute("SELECT id, headword, search_key, pos, ko_gloss, ko_wikt FROM entries ORDER BY is_form_of ASC, id ASC")
    by_hw_pos: dict[tuple[str, str], list[int]] = defaultdict(list)
    by_hw: dict[str, list[int]] = defaultdict(list)
    by_skey: dict[str, list[int]] = defaultdict(list)
    existing_ko: dict[int, str] = {}
    existing_wikt: dict[int, str] = {}

    for eid, hw, skey, pos, ko, ko_w in cur.fetchall():
        by_hw_pos[(hw, pos)].append(eid)
        by_hw[hw].append(eid)
        by_skey[skey].append(eid)
        if ko:
            existing_ko[eid] = ko
        if ko_w:
            existing_wikt[eid] = ko_w

    senses_by_eid: dict[int, list[tuple[int, str | None]]] = defaultdict(list)
    cur.execute(
        "SELECT id, entry_id, ko_gloss FROM senses WHERE COALESCE(tags, '') NOT IN ('LSJ', 'Diorisis') ORDER BY entry_id ASC, sense_order ASC"
    )
    for sid, eid, s_ko in cur.fetchall():
        senses_by_eid[eid].append((sid, s_ko))

    ko_senses_by_key: dict[tuple[str, str | None], list[list[str]]] = defaultdict(list)

    for k_path in ko_paths:
        if not k_path.exists():
            print(f"[Warning] Korean Kaikki file not found, skipping: {k_path}")
            continue
        print(f"Reading Korean Wiktionary dump from {k_path}...")
        with open_text_file(k_path) as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                obj = json.loads(line)
                if obj.get("lang_code") != "grc" and obj.get("lang") != "고대 그리스어":
                    continue
                hw = clean_greek_text((obj.get("word") or "").strip())
                if not hw:
                    continue
                pos_norm = normalize_pos(obj.get("pos") or "")
                for s in obj.get("senses") or []:
                    s_glosses: list[str] = []
                    for g in s.get("glosses") or []:
                        g_clean = g.strip()
                        if g_clean and g_clean not in s_glosses:
                            s_glosses.append(g_clean)
                    if s_glosses:
                        ko_senses_by_key[(hw, pos_norm)].append(s_glosses)

    entry_updates: list[tuple[str, str, int]] = []
    sense_ko_updates: list[tuple[str, int]] = []

    for (hw, pos_norm), sense_lists in ko_senses_by_key.items():
        target_ids = (
            (by_hw_pos.get((hw, pos_norm)) if pos_norm else None)
            or by_hw.get(hw)
            or by_skey.get(make_search_key(hw))
            or []
        )
        if not target_ids:
            continue

        flat_glosses: list[str] = []
        for sl in sense_lists:
            for g in sl:
                if g not in flat_glosses:
                    flat_glosses.append(g)
        merged_str = "; ".join(flat_glosses)

        for eid in target_ids:
            cur_ko = existing_ko.get(eid, "")
            cur_wikt = existing_wikt.get(eid, "")
            new_ko = f"{cur_ko}; {merged_str}" if (cur_ko and merged_str not in cur_ko) else (cur_ko or merged_str)
            new_wikt = f"{cur_wikt}; {merged_str}" if (cur_wikt and merged_str not in cur_wikt) else (cur_wikt or merged_str)
            if new_ko != cur_ko or new_wikt != cur_wikt:
                entry_updates.append((new_ko, new_wikt, eid))
                existing_ko[eid] = new_ko
                existing_wikt[eid] = new_wikt

            db_senses = senses_by_eid.get(eid, [])
            for idx, (sid, s_ko) in enumerate(db_senses):
                if not s_ko and idx < len(sense_lists):
                    sense_ko_updates.append((", ".join(sense_lists[idx]), sid))

    if entry_updates:
        cur.executemany("UPDATE entries SET ko_gloss = ?, ko_wikt = ? WHERE id = ?", entry_updates)
    if sense_ko_updates:
        cur.executemany("UPDATE senses SET ko_gloss = ? WHERE id = ?", sense_ko_updates)
    conn.commit()

    print(
        f"Korean Wiktionary merge complete: updated {len(entry_updates):,} entries "
        f"and {len(sense_ko_updates):,} individual senses."
    )
    return len(entry_updates)


# ==============================================================================
# Diorisis & Morphology Parser
# ==============================================================================

NL_TAG_RE = re.compile(r"</?NL>", re.IGNORECASE)


def _iter_xml_stream(file_obj):
    context = ET.iterparse(file_obj, events=("end",))
    for _, elem in context:
        tag = elem.tag.split("}")[-1]

        if tag == "word":
            form_raw = (elem.attrib.get("form") or "").strip()
            if form_raw:
                for child in elem:
                    if child.tag.split("}")[-1] != "lemma":
                        continue
                    lemma_raw = (child.attrib.get("entry") or "").strip()
                    if not lemma_raw:
                        continue
                    pos_mapped = normalize_pos(
                        child.attrib.get("POS") or child.attrib.get("pos") or ""
                    )
                    analyses = [
                        sub for sub in child if sub.tag.split("}")[-1] == "analysis"
                    ]
                    if analyses:
                        for an in analyses:
                            morph_raw = (an.attrib.get("morph") or "").strip()
                            _, tags_str = parse_morpheus_tag_string(morph_raw)
                            yield form_raw, lemma_raw, pos_mapped, tags_str
                    else:
                        yield form_raw, lemma_raw, pos_mapped, None
            elem.clear()

        elif tag == "analysis":
            form_el = elem.find(".//form")
            lemma_el = elem.find(".//lemma")
            if form_el is not None and lemma_el is not None and form_el.text and lemma_el.text:
                pos_mapped = normalize_pos(elem.findtext(".//pos") or "")
                tag_fields = []
                for field in ("tense", "voice", "mood", "person", "gender", "case", "number", "degree", "dialect"):
                    val = (elem.findtext(f".//{field}") or "").strip()
                    if val:
                        tag_fields.append(val)
                _, parsed_tags = parse_morpheus_tag_string(" ".join(tag_fields))
                yield form_el.text.strip(), lemma_el.text.strip(), pos_mapped, parsed_tags
                elem.clear()


def _extract_tokens_recursive(node):
    if isinstance(node, list):
        for item in node:
            yield from _extract_tokens_recursive(item)
        return

    if not isinstance(node, dict):
        return

    raw_lemma_field = node.get("lemma")
    form_raw = (
        node.get("form")
        or node.get("word")
        or node.get("token")
        or node.get("surface")
        or node.get("text")
    )
    if isinstance(form_raw, str) and form_raw.strip() and raw_lemma_field:
        form_clean_raw = form_raw.strip()
        lemma_items = (
            raw_lemma_field
            if isinstance(raw_lemma_field, list)
            else [raw_lemma_field]
        )
        for lemma_obj in lemma_items:
            if isinstance(lemma_obj, str) and lemma_obj.strip():
                pos_mapped = normalize_pos(node.get("POS") or node.get("pos") or "")
                morph_raw = (node.get("morph") or "").strip()
                _, tags_str = parse_morpheus_tag_string(morph_raw)
                yield form_clean_raw, lemma_obj.strip(), pos_mapped, tags_str
            elif isinstance(lemma_obj, dict):
                lemma_raw = (
                    lemma_obj.get("entry")
                    or lemma_obj.get("lemma")
                    or lemma_obj.get("dict")
                    or lemma_obj.get("headword")
                    or lemma_obj.get("base")
                    or ""
                ).strip()
                if not lemma_raw:
                    continue
                pos_mapped = normalize_pos(
                    lemma_obj.get("POS")
                    or lemma_obj.get("pos")
                    or node.get("POS")
                    or node.get("pos")
                    or ""
                )
                analyses = lemma_obj.get("analyses") or node.get("analyses") or []
                if analyses:
                    for an in analyses:
                        morph_raw = (
                            (an.get("morph") or an.get("tag") or "").strip()
                            if isinstance(an, dict)
                            else str(an).strip()
                        )
                        _, tags_str = parse_morpheus_tag_string(morph_raw)
                        yield form_clean_raw, lemma_raw, pos_mapped, tags_str
                else:
                    morph_raw = (lemma_obj.get("morph") or node.get("morph") or "").strip()
                    _, tags_str = parse_morpheus_tag_string(morph_raw)
                    yield form_clean_raw, lemma_raw, pos_mapped, tags_str
        return

    for val in node.values():
        if isinstance(val, (dict, list)):
            yield from _extract_tokens_recursive(val)


def _iter_json_bytes(raw_bytes: bytes):
    doc = json.loads(raw_bytes.decode("utf-8", errors="replace"))
    yield from _extract_tokens_recursive(doc)


def _iter_morpheus_cruncher_lines(lines):
    current_form = ""
    for raw_line in lines:
        line = raw_line.strip()
        if not line:
            continue

        if "<NL>" in line:
            inner = NL_TAG_RE.sub("", line).strip()
            cols = inner.split("\t")
            head_part = cols[0].strip() if cols else inner
            tokens = head_part.split()
            if len(tokens) >= 2:
                pos_mapped = normalize_pos(tokens[0])
                lemma_tok = tokens[1].strip()
                tag_tokens = tokens[2:] + ([cols[1].strip()] if len(cols) >= 2 and cols[1].strip() else [])
                _, tags_str = parse_morpheus_tag_string(" ".join(tag_tokens))
                form_out = current_form or lemma_tok
                yield form_out, lemma_tok, pos_mapped, tags_str
            continue

        if line.startswith("$"):
            parts = line[1:].split()
            if parts:
                current_form = parts[0].strip()
            continue

        if "from " in line:
            m = re.search(r"\bfrom\s+([^\s,;]+)(.*)$", line)
            if m:
                lemma_tok = m.group(1).strip()
                rest = m.group(2).strip()
                pos_mapped, tags_str = parse_morpheus_tag_string(rest)
                form_out = current_form or lemma_tok
                yield form_out, lemma_tok, pos_mapped, tags_str
            continue

        if not line.startswith("<") and "\t" not in line and "," not in line and len(line.split()) == 1:
            current_form = line


_ACTIVE_CORPUS_PRIO: int = 3
_CORPUS_PRIO_BY_ENTRY: dict[int, int] = {}
_CORPUS_FREQ_BY_ENTRY: dict[int, int] = defaultdict(int)


def iter_morpheus_records(path: Path, source_prio: int | None = None):
    global _ACTIVE_CORPUS_PRIO
    eff_prio = source_prio if source_prio is not None else _detect_corpus_priority(path.name)
    prev_prio = _ACTIVE_CORPUS_PRIO
    _ACTIVE_CORPUS_PRIO = eff_prio
    try:
        yield from _iter_morpheus_records_inner(path, eff_prio)
    finally:
        _ACTIVE_CORPUS_PRIO = prev_prio


def _iter_morpheus_records_inner(path: Path, eff_prio: int):
    global _ACTIVE_CORPUS_PRIO
    if path.is_dir():
        files = sorted(
            p for p in path.rglob("*")
            if p.is_file() and not p.name.startswith(".") and p.suffix.lower() in (".xml", ".json", ".jsonl", ".tsv", ".csv", ".txt", ".gz")
        )
        total = len(files)
        print(f"Found {total:,} morphology/corpus file(s) in directory: {path}")
        for idx, sub_path in enumerate(files, start=1):
            if idx % 100 == 0 or idx == total:
                print(f"  Reading file {idx:,}/{total:,} ({sub_path.name})...")
            sub_prio = _detect_corpus_priority(sub_path.name)
            if sub_prio == 3 and eff_prio in (1, 2):
                sub_prio = eff_prio
            yield from iter_morpheus_records(sub_path, source_prio=sub_prio)
        return

    name_lower = path.name.lower()

    if name_lower.endswith(".zip"):
        with zipfile.ZipFile(path, "r") as zf:
            all_names = zf.namelist()
            members = sorted(
                m for m in all_names
                if not m.endswith("/")
                and "__MACOSX" not in m
                and not Path(m).name.startswith(".")
                and Path(m).suffix.lower() in (".xml", ".json", ".jsonl", ".tsv", ".csv", ".txt")
            )
            total = len(members)
            print(f"Found {total:,} data file(s) inside ZIP: {path.name}")
            if total == 0:
                nested = [m for m in all_names if m.lower().endswith((".zip", ".tar.gz", ".tgz"))]
                for n_name in nested:
                    print(f"  Opening nested archive: {n_name}")
                    raw_nested = zf.read(n_name)
                    if n_name.lower().endswith(".zip"):
                        with zipfile.ZipFile(io.BytesIO(raw_nested), "r") as inner_zf:
                            for im in sorted(inner_zf.namelist()):
                                if Path(im).suffix.lower() == ".json" and not Path(im).name.startswith("."):
                                    yield from _iter_json_bytes(inner_zf.read(im))
                                elif Path(im).suffix.lower() == ".xml" and not Path(im).name.startswith("."):
                                    with inner_zf.open(im) as xf:
                                        yield from _iter_xml_stream(xf)
                    else:
                        with tarfile.open(fileobj=io.BytesIO(raw_nested), mode="r:gz") as tf:
                            for tm in tf.getmembers():
                                if tm.isfile() and Path(tm.name).suffix.lower() == ".json":
                                    f_obj = tf.extractfile(tm)
                                    if f_obj:
                                        yield from _iter_json_bytes(f_obj.read())
                return

            for idx, member in enumerate(members, start=1):
                if idx % 100 == 0 or idx == total:
                    print(f"  Reading ZIP entry {idx:,}/{total:,} ({Path(member).name})...")
                m_prio = _detect_corpus_priority(member)
                if m_prio == 3 and eff_prio in (1, 2):
                    m_prio = eff_prio
                _ACTIVE_CORPUS_PRIO = m_prio
                m_low = member.lower()
                if m_low.endswith(".xml"):
                    with zf.open(member, "r") as raw_bin:
                        yield from _iter_xml_stream(raw_bin)
                elif m_low.endswith(".json"):
                    yield from _iter_json_bytes(zf.read(member))
                else:
                    text_io = io.TextIOWrapper(zf.open(member, "r"), encoding="utf-8", errors="replace")
                    yield from _iter_delimited_or_cruncher(text_io, m_low.endswith(".jsonl"))
        return

    if ".xml" in name_lower:
        with open_text_file(path) as f:
            yield from _iter_xml_stream(f)
        return

    if name_lower.endswith(".json") or name_lower.endswith(".json.gz"):
        with open_text_file(path) as f:
            yield from _iter_json_bytes(f.read().encode("utf-8"))
        return

    with open_text_file(path) as f:
        yield from _iter_delimited_or_cruncher(f, ".jsonl" in name_lower)


def _iter_delimited_or_cruncher(f, is_jsonl: bool):
    if is_jsonl:
        for line in f:
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            form_raw = (obj.get("form") or obj.get("word") or "").strip()
            lemma_raw = (obj.get("lemma") or obj.get("headword") or "").strip()
            pos_val = obj.get("pos") or obj.get("POS") or ""
            code = (obj.get("morph") or obj.get("code") or obj.get("tags") or "").strip()
            dialect = (obj.get("dialect") or "").strip()
            if form_raw and lemma_raw:
                pos_from_code, tags_str = parse_morpheus_tag_string(code, dialect)
                pos_final = normalize_pos(str(pos_val)) or pos_from_code
                yield form_raw, lemma_raw, pos_final, tags_str
        return

    cruncher_buffer: list[str] = []
    for line in f:
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        if "<NL>" in s or s.startswith("$") or "from " in s:
            cruncher_buffer.append(s)
            continue

        sep = "\t" if "\t" in s else ("," if "," in s and "\t" not in s else None)
        parts = s.split(sep) if sep else s.split()
        if len(parts) >= 2:
            form_raw = parts[0].strip()
            lemma_raw = parts[1].strip()
            if form_raw.lower() in ("form", "token", "word") and lemma_raw.lower() in ("lemma", "headword"):
                continue
            p2 = parts[2].strip() if len(parts) >= 3 else ""
            p3 = parts[3].strip() if len(parts) >= 4 else ""
            pos_direct = normalize_pos(p2)
            if pos_direct:
                _, tags_str = parse_morpheus_tag_string(p3)
                yield form_raw, lemma_raw, pos_direct, tags_str
            else:
                pos_from_code, tags_str = parse_morpheus_tag_string(" ".join(x for x in (p2, p3) if x))
                yield form_raw, lemma_raw, pos_from_code, tags_str
        elif len(parts) == 1 and not s.startswith("<"):
            cruncher_buffer.append(s)

    if cruncher_buffer:
        yield from _iter_morpheus_cruncher_lines(cruncher_buffer)


def find_simplex_root(lemma_clean: str, existing_hw_set: set[str]) -> str | None:
    for pref in GREEK_PREVERBS:
        if not lemma_clean.startswith(pref) or len(lemma_clean) <= len(pref) + 2:
            continue
        rem = lemma_clean[len(pref):]
        candidates = [rem]
        if rem.startswith("ρ") and not rem.startswith("ῥ"):
            candidates.append("ῥ" + rem[1:])
            if rem.startswith("ρρ"):
                candidates.append("ῥ" + rem[2:])
        for cand in candidates:
            if cand in existing_hw_set:
                return cand
    return None


def merge_morpheus_files(
    conn: sqlite3.Connection,
    morpheus_paths: list[Path],
    seen_global_forms: set[tuple[int, str, str | None]],
    next_entry_id: list[int],
    source_label: str = "Diorisis/Morphology",
    batch_size: int = 50000,
) -> tuple[int, int]:
    cur = conn.cursor()
    print(f"Building lemma lookup table for {source_label} merge...")

    cur.execute(
        """
        SELECT entry_id, form_of_lemma, tags, gloss
        FROM senses
        WHERE form_of_lemma IS NOT NULL AND form_of_lemma != ''
        """
    )
    fof_target_by_id: dict[int, str] = {}
    fof_degree_by_id: dict[int, str] = {}
    for eid, target_hw, s_tags, s_gloss in cur.fetchall():
        if eid not in fof_target_by_id:
            primary_hw = target_hw.split(",")[0].strip()
            if primary_hw:
                fof_target_by_id[eid] = primary_hw
        if eid not in fof_degree_by_id:
            t_low = {t.strip().lower() for t in (s_tags or "").split(",") if t.strip()}
            if "superlative" in t_low:
                fof_degree_by_id[eid] = "superlative"
            elif "comparative" in t_low:
                fof_degree_by_id[eid] = "comparative"
            elif s_gloss:
                m_deg = DEGREE_GLOSS_RE.search(s_gloss)
                if m_deg:
                    fof_degree_by_id[eid] = m_deg.group(1).lower()

    exact_by_hw_pos: dict[tuple[str, str], int] = {}
    exact_by_hw: dict[str, list[tuple[int, str]]] = defaultdict(list)
    by_skey_pos: dict[tuple[str, str], int] = {}
    by_skey: dict[str, list[tuple[int, str]]] = defaultdict(list)
    is_fof_by_id: dict[int, int] = {}

    cur.execute(
        """
        SELECT id, headword, search_key, pos, is_form_of
        FROM entries
        ORDER BY is_form_of ASC, id ASC
        """
    )
    for eid, hw, skey, pos, is_fof in cur.fetchall():
        is_fof_by_id[eid] = is_fof
        if (hw, pos) not in exact_by_hw_pos:
            exact_by_hw_pos[(hw, pos)] = eid
        exact_by_hw[hw].append((eid, pos))

        if (skey, pos) not in by_skey_pos:
            by_skey_pos[(skey, pos)] = eid
        by_skey[skey].append((eid, pos))

    known_hw_set = set(exact_by_hw.keys())

    def lookup_single(cand: str, pos: str | None) -> int | None:
        if pos and (cand, pos) in exact_by_hw_pos:
            return exact_by_hw_pos[(cand, pos)]
        if cand in exact_by_hw:
            return exact_by_hw[cand][0][0]
        skey = make_search_key(cand)
        if pos and (skey, pos) in by_skey_pos:
            return by_skey_pos[(skey, pos)]
        if skey in by_skey:
            return by_skey[skey][0][0]
        return None

    new_entries_batch: list[tuple[int, str, str, str, str]] = []
    new_senses_batch: list[tuple[int, str, str, str | None]] = []

    def resolve_or_create_entry_id(lemma_clean: str, pos: str | None) -> tuple[int | None, bool, str | None]:
        for cand in generate_lemma_variants(lemma_clean, pos):
            eid = lookup_single(cand, pos)
            if eid is not None:
                if is_fof_by_id.get(eid) == 1 and eid in fof_target_by_id:
                    redirected = lookup_single(fof_target_by_id[eid], pos)
                    if redirected is not None:
                        return redirected, False, fof_degree_by_id.get(eid)
                return eid, False, None

        if not is_valid_greek_token(lemma_clean):
            return None, False, None

        new_eid = next_entry_id[0]
        next_entry_id[0] += 1
        effective_pos = pos or infer_pos_from_headword(lemma_clean)
        skey = make_search_key(lemma_clean)
        new_entries_batch.append((new_eid, lemma_clean, lemma_clean, skey, effective_pos))

        simplex_root = find_simplex_root(lemma_clean, known_hw_set)
        gloss_text = (
            f"Classical Greek lemma attested in {source_label} (see simplex root or Logeion for full definition)."
            if simplex_root
            else f"Classical Greek lemma attested in {source_label} (consult Logeion for full LSJ definition)."
        )
        new_senses_batch.append((new_eid, gloss_text, source_label, simplex_root))

        exact_by_hw_pos[(lemma_clean, effective_pos)] = new_eid
        exact_by_hw[lemma_clean].append((new_eid, effective_pos))
        by_skey_pos[(skey, effective_pos)] = new_eid
        by_skey[skey].append((new_eid, effective_pos))
        return new_eid, True, None

    added_forms = 0
    created_entries = 0
    raw_yielded = 0
    seen_raw_records: set[tuple[str, str, str | None, str | None]] = set()
    form_batch: list[tuple[int, str, str, str, str | None]] = []

    def flush_batches() -> None:
        if new_entries_batch:
            cur.executemany(
                """
                INSERT INTO entries (id, headword, headword_raw, search_key, pos, is_form_of)
                VALUES (?, ?, ?, ?, ?, 0)
                """,
                new_entries_batch,
            )
            new_entries_batch.clear()
        if new_senses_batch:
            cur.executemany(
                """
                INSERT INTO senses (entry_id, sense_order, gloss, tags, form_of_lemma)
                VALUES (?, 1, ?, ?, ?)
                """,
                new_senses_batch,
            )
            new_senses_batch.clear()
        if form_batch:
            cur.executemany(
                """
                INSERT INTO forms (entry_id, form, form_raw, search_key, tags)
                VALUES (?, ?, ?, ?, ?)
                """,
                form_batch,
            )
            form_batch.clear()
        conn.commit()

    for m_path in morpheus_paths:
        if not m_path.exists():
            print(f"[Warning] Path not found, skipping: {m_path}")
            continue
        print(f"Merging {source_label} data from {m_path}...")

        for form_raw, lemma_raw, pos, tags_str in iter_morpheus_records(m_path):
            raw_yielded += 1
            norm_tags = canonicalize_tags_str(tags_str)
            raw_sig = (form_raw, lemma_raw, pos, norm_tags)
            if raw_sig in seen_raw_records:
                continue
            seen_raw_records.add(raw_sig)

            lemma_stripped = TRAILING_DIGITS_RE.sub("", lemma_raw.strip())
            lemma_uni = clean_greek_text(beta_to_unicode(lemma_stripped))
            if not lemma_uni:
                continue

            form_uni = clean_greek_text(beta_to_unicode(form_raw))
            if not is_valid_greek_token(form_uni):
                continue
            form_uni = normalize_form_orthography(form_uni, lemma_uni)

            entry_id, is_new, inherited_degree = resolve_or_create_entry_id(lemma_uni, pos)
            if entry_id is None:
                continue
            if is_new:
                created_entries += 1
            if source_label == "Diorisis":
                _CORPUS_FREQ_BY_ENTRY[entry_id] += 1
                cur_p = _CORPUS_PRIO_BY_ENTRY.get(entry_id)
                if cur_p is None or _ACTIVE_CORPUS_PRIO < cur_p:
                    _CORPUS_PRIO_BY_ENTRY[entry_id] = _ACTIVE_CORPUS_PRIO

            effective_tags = norm_tags
            if inherited_degree:
                cur_t = [t.strip() for t in (norm_tags or "").split(",") if t.strip()]
                if not any(t.lower() in ("positive", "comparative", "superlative") for t in cur_t):
                    cur_t.append(inherited_degree)
                    effective_tags = canonicalize_tags_str(", ".join(cur_t))

            dedup_key = (entry_id, form_uni, effective_tags)
            if dedup_key in seen_global_forms:
                continue
            seen_global_forms.add(dedup_key)

            form_skey = make_search_key(form_uni)
            form_batch.append((entry_id, form_uni, form_raw, form_skey, effective_tags))
            added_forms += 1

            if len(form_batch) >= batch_size:
                flush_batches()

    flush_batches()

    print(
        f"[{source_label}] merge complete: scanned {raw_yielded:,} tokens, "
        f"added {added_forms:,} new unique inflected forms, "
        f"created {created_entries:,} missing lemmas."
    )
    return created_entries, added_forms


def inherit_compound_verb_forms(
    conn: sqlite3.Connection,
    seen_global_forms: set[tuple[int, str, str | None]],
) -> None:
    """활용형이 0건인 미등록 합성동사에 한해서만 단순동사 활용형을 보조 상속합니다."""
    cur = conn.cursor()
    cur.execute(
        """
        SELECT e.id, e.headword, e.search_key, COUNT(f.id) AS f_cnt
        FROM entries e
        LEFT JOIN forms f ON f.entry_id = e.id
        WHERE e.pos = 'verb' AND e.is_form_of = 0
        GROUP BY e.id
        """
    )
    verb_rows = cur.fetchall()
    simplex_by_hw: dict[str, tuple[int, str]] = {}
    empty_compound_verbs: list[tuple[int, str]] = []

    for eid, hw, skey, f_cnt in verb_rows:
        if f_cnt >= 5:
            simplex_by_hw[hw] = (eid, skey)
        elif f_cnt == 0:
            empty_compound_verbs.append((eid, hw))

    simplex_forms_cache: dict[int, list[tuple[str, str | None]]] = {}
    batch: list[tuple[int, str, str, str, str | None]] = []
    added = 0

    for comp_id, comp_hw in empty_compound_verbs:
        for pref in GREEK_PREVERBS:
            if not comp_hw.startswith(pref) or len(comp_hw) <= len(pref) + 2:
                continue
            rem = comp_hw[len(pref):]
            candidates = [rem]
            if rem.startswith("ρ") and not rem.startswith("ῥ"):
                candidates.append("ῥ" + rem[1:])
                if rem.startswith("ρρ"):
                    candidates.append("ῥ" + rem[2:])

            matched_simplex = None
            for cand in candidates:
                if cand in simplex_by_hw:
                    matched_simplex = simplex_by_hw[cand]
                    break

            if not matched_simplex:
                continue

            simp_id, simp_skey = matched_simplex
            if simp_id == comp_id:
                continue

            if simp_id not in simplex_forms_cache:
                cur.execute(
                    "SELECT DISTINCT form, tags FROM forms WHERE entry_id = ?",
                    (simp_id,),
                )
                simplex_forms_cache[simp_id] = cur.fetchall()

            stem_prefix = simp_skey[:2]
            for s_form, s_tags in simplex_forms_cache[simp_id]:
                s_form_skey = make_search_key(s_form)
                if not s_form_skey.startswith(stem_prefix):
                    continue
                new_form = normalize_form_orthography(pref + s_form, comp_hw)
                norm_tags = canonicalize_tags_str(s_tags)
                dedup_key = (comp_id, new_form, norm_tags)
                if dedup_key in seen_global_forms:
                    continue
                seen_global_forms.add(dedup_key)
                batch.append(
                    (comp_id, new_form, new_form, make_search_key(new_form), norm_tags)
                )
                added += 1
            break

    if batch:
        cur.executemany(
            """
            INSERT INTO forms (entry_id, form, form_raw, search_key, tags)
            VALUES (?, ?, ?, ?, ?)
            """,
            batch,
        )
        conn.commit()

    print(f"Compound verb inheritance (zero-form verbs only) complete: added {added:,} forms.")


def propagate_degree_metadata(conn: sqlite3.Connection) -> tuple[int, int, int]:
    """
    비교급·최상급 파생 표제어(예: κάλλιστος -> καλός)의 굴절형 목록을 기준으로
    1) 파생 표제어의 grammar_json(degree, degree_of)을 보완하고,
    2) 파생 표제어 자체의 누락된 forms 태그에 comparative/superlative를 채우며,
    3) 원급 표제어(καλός 등) 아래 Diorisis 등에서 유입된 동일 굴절형(κάλλιστον 등)에도
       해당 degree 태그를 전파합니다.
    (인덱스 생성 전 단계에서도 수 초 내에 완료되도록 단일 순차 스캔으로 처리합니다.)
    """
    print("Propagating comparative/superlative degree metadata...")
    cur = conn.cursor()

    cur.execute(
        "SELECT id, headword, search_key, pos, grammar_json, is_form_of FROM entries"
    )
    entries_by_id: dict[int, tuple[str, str, str, dict, int]] = {}
    pos_lookup: dict[tuple[str, str], list[int]] = defaultdict(list)
    hw_lookup: dict[str, list[int]] = defaultdict(list)
    deg_hw_to_eids: dict[tuple[str, str], list[int]] = defaultdict(list)
    adj_adv_eids: set[int] = set()

    for eid, hw, skey, pos, g_json, is_fof in cur.fetchall():
        gr = json.loads(g_json) if g_json else {}
        entries_by_id[eid] = (hw, skey, pos, gr, is_fof)
        if is_fof == 0:
            pos_lookup[(hw, pos)].append(eid)
            hw_lookup[hw].append(eid)
        if pos in ("adj", "adv"):
            adj_adv_eids.add(eid)
            deg_hw_to_eids[(hw, pos)].append(eid)

    deg_entries: dict[int, tuple[str, str | None]] = {}
    for eid, (hw, skey, pos, gr, _) in entries_by_id.items():
        if gr.get("degree") in ("comparative", "superlative"):
            deg_entries[eid] = (gr["degree"], gr.get("degree_of"))

    # Pass 1: 단일 순차 스캔으로 원급 표제어(καλός)의 comparative/superlative 굴절형에서 파생 표제어(κάλλιστος) 역매핑 보완
    entry_gr_updates: list[tuple[str, int]] = []
    scan_cur = conn.cursor()
    scan_cur.execute("SELECT entry_id, form, tags FROM forms")
    while True:
        chunk = scan_cur.fetchmany(100000)
        if not chunk:
            break
        for pos_eid, f_text, f_tags in chunk:
            if pos_eid not in adj_adv_eids or not f_tags:
                continue
            if "comparative" not in f_tags and "superlative" not in f_tags:
                continue
            pos_hw, pos_sk, pos_pos, _, _ = entries_by_id[pos_eid]
            if make_search_key(f_text) == pos_sk:
                continue
            t_low = {t.strip().lower() for t in f_tags.split(",") if t.strip()}
            deg = (
                "superlative"
                if "superlative" in t_low
                else ("comparative" if "comparative" in t_low else None)
            )
            if not deg:
                continue
            for deg_eid in deg_hw_to_eids.get((f_text, pos_pos), []):
                if deg_eid == pos_eid or deg_eid in deg_entries:
                    continue
                deg_entries[deg_eid] = (deg, pos_hw)
                hw, skey, pos, gr, is_fof = entries_by_id[deg_eid]
                gr["degree"] = deg
                gr["degree_of"] = pos_hw
                entries_by_id[deg_eid] = (hw, skey, pos, gr, is_fof)
                entry_gr_updates.append((json.dumps(gr, ensure_ascii=False), deg_eid))

    if entry_gr_updates:
        cur.executemany("UPDATE entries SET grammar_json = ? WHERE id = ?", entry_gr_updates)

    # Pass 2: 단일 순차 스캔으로 파생 표제어 자체의 굴절형 수집 및 누락 degree 태그 보완
    deg_form_updates: list[tuple[str, int]] = []
    deg_forms_by_eid: dict[int, set[str]] = {
        deg_eid: {entries_by_id[deg_eid][0]} for deg_eid in deg_entries
    }

    if deg_entries:
        scan_cur.execute("SELECT id, entry_id, form, tags FROM forms")
        while True:
            chunk = scan_cur.fetchmany(100000)
            if not chunk:
                break
            for fid, eid, f_text, f_tags in chunk:
                deg_info = deg_entries.get(eid)
                if deg_info is None:
                    continue
                deg = deg_info[0]
                deg_forms_by_eid[eid].add(f_text)
                t_list = [t.strip() for t in (f_tags or "").split(",") if t.strip()]
                if not any(t.lower() in ("positive", "comparative", "superlative") for t in t_list):
                    t_list.append(deg)
                    new_tags = canonicalize_tags_str(", ".join(t_list))
                    if new_tags:
                        deg_form_updates.append((new_tags, fid))

    if deg_form_updates:
        cur.executemany("UPDATE forms SET tags = ? WHERE id = ?", deg_form_updates)

    # 원급 표제어(καλός 등)별 전파 맵 구축 + 원급 표제어 grammar_json에 comparative/superlative 연결 보완
    by_pos_exact: dict[int, dict[str, set[str]]] = defaultdict(lambda: defaultdict(set))
    by_pos_skey: dict[int, dict[str, set[str]]] = defaultdict(lambda: defaultdict(set))
    pos_gr_updates: dict[int, dict[str, Any]] = {}

    for deg_eid, (deg, deg_of_hw) in deg_entries.items():
        deg_hw, deg_sk, deg_pos, _, _ = entries_by_id[deg_eid]
        if not deg_of_hw or make_search_key(deg_of_hw) == deg_sk:
            continue
        target_pos_eids = pos_lookup.get((deg_of_hw, deg_pos)) or hw_lookup.get(deg_of_hw) or []
        pos_sk = make_search_key(deg_of_hw)
        deg_forms_set = deg_forms_by_eid.get(deg_eid, {deg_hw})

        for pos_eid in target_pos_eids:
            if pos_eid == deg_eid:
                continue
            p_hw, p_sk, p_pos, p_gr, p_fof = entries_by_id[pos_eid]
            if not p_gr.get("degree"):
                existing_list = p_gr.get(deg)
                if isinstance(existing_list, str):
                    existing_list = [existing_list]
                elif not isinstance(existing_list, list):
                    existing_list = []
                if deg_hw not in existing_list and len(existing_list) < 3:
                    existing_list.append(deg_hw)
                    p_gr[deg] = existing_list
                    entries_by_id[pos_eid] = (p_hw, p_sk, p_pos, p_gr, p_fof)
                    pos_gr_updates[pos_eid] = p_gr

            for f_text in deg_forms_set:
                f_sk = make_search_key(f_text)
                if f_sk == pos_sk:
                    continue
                by_pos_exact[pos_eid][f_text].add(deg)
                by_pos_skey[pos_eid][f_sk].add(deg)

    if pos_gr_updates:
        cur.executemany(
            "UPDATE entries SET grammar_json = ? WHERE id = ?",
            [(json.dumps(gr_obj, ensure_ascii=False), eid) for eid, gr_obj in pos_gr_updates.items()],
        )

    # Pass 3: 단일 순차 스캔으로 원급 표제어(καλός 등) 아래 동일 어형에 degree 태그 보강
    target_pos_set = set(by_pos_exact.keys()) | set(by_pos_skey.keys())
    pos_form_updates: list[tuple[str, int]] = []
    if target_pos_set:
        scan_cur.execute("SELECT id, entry_id, form, search_key, tags FROM forms")
        while True:
            chunk = scan_cur.fetchmany(100000)
            if not chunk:
                break
            for fid, pos_eid, f_text, f_sk, f_tags in chunk:
                if pos_eid not in target_pos_set:
                    continue
                degs = by_pos_exact.get(pos_eid, {}).get(f_text)
                if not degs or len(degs) != 1:
                    degs = by_pos_skey.get(pos_eid, {}).get(f_sk)
                if not degs or len(degs) != 1:
                    continue
                deg = next(iter(degs))
                t_list = [t.strip() for t in (f_tags or "").split(",") if t.strip()]
                if any(t.lower() in ("positive", "comparative", "superlative") for t in t_list):
                    continue
                t_list.append(deg)
                new_tags = canonicalize_tags_str(", ".join(t_list))
                if new_tags:
                    pos_form_updates.append((new_tags, fid))

    if pos_form_updates:
        cur.executemany("UPDATE forms SET tags = ? WHERE id = ?", pos_form_updates)

    conn.commit()
    print(
        f"Degree metadata propagation complete: updated {len(entry_gr_updates):,} degree entries, "
        f"{len(deg_form_updates):,} degree-entry forms, and enriched {len(pos_form_updates):,} positive-entry forms."
    )
    return len(entry_gr_updates), len(deg_form_updates), len(pos_form_updates)



def build_database(
    jsonl_path: Path,
    db_path: Path,
    lsj_paths: list[Path] | None = None,
    morpheus_paths: list[Path] | None = None,
    morph_db_paths: list[Path] | None = None,
    ko_kaikki_paths: list[Path] | None = None,
    mp_log_path: Path | None = None,
    batch_size: int = 20000,
) -> None:
    global _ACTIVE_TAG_TRACKER
    _ACTIVE_TAG_TRACKER = TagAuditTracker()
    conn = sqlite3.connect(db_path)
    init_db(conn)
    cur = conn.cursor()

    entry_count = 0
    next_entry_id = [1]
    ko_from_en_count = 0
    ko_sense_matched_count = 0
    entry_batch: list[tuple[Any, ...]] = []
    sense_batch: list[tuple[Any, ...]] = []
    form_batch: list[tuple[Any, ...]] = []
    seen_global_forms: set[tuple[int, str, str | None]] = set()

    with open_text_file(jsonl_path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue

            data = json.loads(line)
            if data.get("lang_code") != "grc":
                continue

            headword_raw = data.get("word", "").strip()
            if not headword_raw:
                continue

            headword = clean_greek_text(headword_raw)
            search_key = make_search_key(headword)
            pos = data.get("pos", "unknown").strip()
            etymology = data.get("etymology_text")
            entry_tags = list(data.get("tags") or []) + list(data.get("raw_tags") or [])
            head_templates = data.get("head_templates") or []

            senses = data.get("senses") or []
            if not senses:
                continue

            parsed_senses_meta: list[dict[str, Any]] = []
            all_form_of = True

            for idx, sense in enumerate(senses, start=1):
                raw_g_list = [g.strip() for g in (sense.get("glosses") or sense.get("raw_glosses") or []) if g and g.strip()]
                if not raw_g_list:
                    continue
                gloss_text = " — ".join(raw_g_list)
                if not gloss_text:
                    continue

                sense_tags = canonicalize_tags_list(
                    list(sense.get("tags") or []) + list(sense.get("raw_tags") or []),
                    source="Kaikki (senses)",
                )
                if "form-of" not in sense_tags:
                    all_form_of = False

                sense_topics = sense.get("topics") or []
                form_of_list = sense.get("form_of") or sense.get("alt_of") or []
                form_of_words: list[str] = []
                for fo_item in form_of_list:
                    if isinstance(fo_item, dict):
                        w = clean_greek_text(fo_item.get("word", ""))
                        if w and w not in form_of_words:
                            form_of_words.append(w)
                form_of_lemma = ", ".join(form_of_words) if form_of_words else None

                examples_list: list[list[str]] = []
                for ex in sense.get("examples") or []:
                    if isinstance(ex, dict) and ex.get("text"):
                        g_txt = clean_greek_text(ex.get("text", ""))
                        e_txt = (ex.get("english") or ex.get("translation") or "").strip()
                        r_txt = (ex.get("ref") or "").strip()
                        if g_txt:
                            examples_list.append([g_txt, e_txt, r_txt])
                            if len(examples_list) >= 3:
                                break
                ex_grc = examples_list[0][0] if examples_list else None
                ex_eng = (examples_list[0][1] or None) if examples_list else None
                examples_json = (
                    json.dumps(examples_list, ensure_ascii=False)
                    if examples_list
                    else None
                )

                direct_ko: list[str] = []
                for tr in sense.get("translations") or []:
                    if isinstance(tr, dict) and (tr.get("code") == "ko" or tr.get("lang_code") == "ko"):
                        w = (tr.get("word") or "").strip()
                        if w and w not in direct_ko:
                            direct_ko.append(w)

                parsed_senses_meta.append({
                    "order": idx,
                    "raw_glosses": raw_g_list,
                    "gloss_text": gloss_text,
                    "tags": ", ".join(sense_tags) if sense_tags else None,
                    "topics": ", ".join(sense_topics) if sense_topics else None,
                    "ex_grc": ex_grc,
                    "ex_eng": ex_eng,
                    "examples_json": examples_json,
                    "form_of_lemma": form_of_lemma or None,
                    "direct_ko": direct_ko,
                })

            if not parsed_senses_meta:
                continue

            per_sense_ko, ko_wikt_val, ko_gloss_val = match_kaikki_ko_translations(
                parsed_senses_meta,
                data.get("translations") or [],
            )
            if ko_gloss_val:
                ko_from_en_count += 1
            ko_sense_matched_count += sum(1 for k in per_sense_ko if k)

            is_form_of = 1 if all_form_of else 0
            entry_degree, entry_degree_of = detect_entry_degree(
                pos, entry_tags, parsed_senses_meta, is_form_of
            )

            clean_forms: list[tuple[str, list[str]]] = []
            dedup_forms: list[tuple[str, str, str, str | None]] = []
            seen_forms = set()

            for form_obj in data.get("forms") or []:
                form_raw = (form_obj.get("form") or "").strip()
                if not form_raw or form_raw == "-" or LATIN_RE.search(form_raw):
                    continue

                f_tags_raw = list(form_obj.get("tags") or []) + list(form_obj.get("raw_tags") or [])
                if any(tag in IGNORED_FORM_TAGS for tag in f_tags_raw):
                    continue

                if entry_degree and not any(
                    t.lower() in ("positive", "comparative", "superlative")
                    for t in f_tags_raw
                ):
                    f_tags_raw.append(entry_degree)

                f_tags = canonicalize_tags_list(f_tags_raw, source="Kaikki (forms)")
                form_clean = normalize_form_orthography(clean_greek_text(form_raw), headword)
                form_skey = make_search_key(form_clean)
                tags_str = ", ".join(f_tags) if f_tags else None

                dedup_key = (form_clean, tags_str)
                if dedup_key in seen_forms:
                    continue
                seen_forms.add(dedup_key)

                clean_forms.append((form_clean, f_tags))
                dedup_forms.append((form_clean, form_raw, form_skey, tags_str))

            grammar_json = (
                extract_grammar_info(
                    headword,
                    pos,
                    entry_tags,
                    head_templates,
                    clean_forms,
                    degree=entry_degree,
                    degree_of=entry_degree_of,
                    parsed_senses_meta=parsed_senses_meta,
                )
                if (not is_form_of or entry_degree)
                else None
            )

            entry_id = next_entry_id[0]
            next_entry_id[0] += 1
            entry_count += 1

            entry_batch.append((
                entry_id,
                headword,
                headword_raw,
                search_key,
                pos,
                grammar_json,
                etymology,
                is_form_of,
                ko_gloss_val,
                ko_wikt_val,
            ))

            for sm, s_ko in zip(parsed_senses_meta, per_sense_ko):
                sense_batch.append((
                    entry_id,
                    sm["order"],
                    sm["gloss_text"],
                    s_ko,
                    sm["tags"],
                    sm["topics"],
                    sm["ex_grc"],
                    sm["ex_eng"],
                    sm["examples_json"],
                    sm["form_of_lemma"],
                ))

            for f_clean, f_raw, f_skey, t_str in dedup_forms:
                form_batch.append((entry_id, f_clean, f_raw, f_skey, t_str))
                seen_global_forms.add((entry_id, f_clean, t_str))

            if entry_count % batch_size == 0:
                cur.executemany(
                    """
                    INSERT INTO entries (id, headword, headword_raw, search_key, pos, grammar_json, etymology, is_form_of, ko_gloss, ko_wikt)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                    """,
                    entry_batch,
                )
                cur.executemany(
                    """
                    INSERT INTO senses (entry_id, sense_order, gloss, ko_gloss, tags, topics, example_grc, example_eng, examples_json, form_of_lemma)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                    """,
                    sense_batch,
                )
                cur.executemany(
                    """
                    INSERT INTO forms (entry_id, form, form_raw, search_key, tags)
                    VALUES (?, ?, ?, ?, ?)
                    """,
                    form_batch,
                )
                conn.commit()
                entry_batch.clear()
                sense_batch.clear()
                form_batch.clear()
                print(f"Processed {entry_count:,} Kaikki entries...")

    if entry_batch:
        cur.executemany(
            """
            INSERT INTO entries (id, headword, headword_raw, search_key, pos, grammar_json, etymology, is_form_of, ko_gloss, ko_wikt)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            entry_batch,
        )
    if sense_batch:
        cur.executemany(
            """
            INSERT INTO senses (entry_id, sense_order, gloss, ko_gloss, tags, topics, example_grc, example_eng, examples_json, form_of_lemma)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            sense_batch,
        )
    if form_batch:
        cur.executemany(
            """
            INSERT INTO forms (entry_id, form, form_raw, search_key, tags)
            VALUES (?, ?, ?, ?, ?)
            """,
            form_batch,
        )
    conn.commit()
    print(
        f"Extracted {ko_from_en_count:,} Korean entry translations "
        f"({ko_sense_matched_count:,} matched to individual English senses) from Kaikki JSONL."
    )

    created_lsj_entries = 0
    if lsj_paths:
        created_lsj_entries = merge_lsj_files(conn, lsj_paths, next_entry_id)

    created_morph_entries = 0
    added_morph_forms = 0
    if morph_db_paths:
        created_morph_entries, added_morph_forms = merge_morpheus_files(
            conn, morph_db_paths, seen_global_forms, next_entry_id, source_label="Morphology"
        )

    created_corpus_entries = 0
    added_corpus_forms = 0
    if morpheus_paths:
        created_corpus_entries, added_corpus_forms = merge_morpheus_files(
            conn, morpheus_paths, seen_global_forms, next_entry_id, source_label="Diorisis"
        )

    if ko_kaikki_paths:
        merge_korean_kaikki(conn, ko_kaikki_paths)

    inherit_compound_verb_forms(conn, seen_global_forms)

    added_cols = ensure_lexicon_columns(conn)
    effective_mp_log = mp_log_path or db_path.with_name(f"{db_path.stem}_mediopassive_lsj_log.json")
    linked_mp_total, mp_extracted_total = link_mediopassive_lsj(conn, log_path=effective_mp_log)
    if added_cols:
        print(f"Added lexicon columns: {', '.join(added_cols)}")
    print(
        f"Mediopassive LSJ link complete: linked {linked_mp_total:,} entries "
        f"(extracted Med./Pass. sections: {mp_extracted_total:,})."
    )

    propagate_degree_metadata(conn)
    if _CORPUS_PRIO_BY_ENTRY or _CORPUS_FREQ_BY_ENTRY:
        p_cur = conn.cursor()
        e_cols = {r[1] for r in p_cur.execute("PRAGMA table_info(entries)").fetchall()}
        if "corpus_prio" not in e_cols:
            p_cur.execute("ALTER TABLE entries ADD COLUMN corpus_prio INTEGER NOT NULL DEFAULT 3")
        if "corpus_freq" not in e_cols:
            p_cur.execute("ALTER TABLE entries ADD COLUMN corpus_freq INTEGER NOT NULL DEFAULT 0")
        all_corpus_eids = set(_CORPUS_PRIO_BY_ENTRY.keys()) | set(_CORPUS_FREQ_BY_ENTRY.keys())
        prio_updates = [
            (
                _CORPUS_PRIO_BY_ENTRY.get(eid, 3),
                _CORPUS_FREQ_BY_ENTRY.get(eid, 0),
                eid,
            )
            for eid in all_corpus_eids
        ]
        p_cur.executemany(
            "UPDATE entries SET corpus_prio = ?, corpus_freq = ? WHERE id = ?",
            prio_updates,
        )
        conn.commit()
        p_cnt = sum(1 for v in _CORPUS_PRIO_BY_ENTRY.values() if v == 1)
        h_cnt = sum(1 for v in _CORPUS_PRIO_BY_ENTRY.values() if v == 2)
        print(f"Saved Diorisis priority metadata -> Plato={p_cnt:,} entries, Homer={h_cnt:,} entries, total={len(all_corpus_eids):,}.")
    merged_forms, enriched_forms = create_indexes_and_merge_forms(conn)
    conn.close()

    if _ACTIVE_TAG_TRACKER is not None:
        tag_report_path = db_path.with_name(f"{db_path.stem}_tag_mapping_report.json")
        tag_report_path.write_text(
            json.dumps(_ACTIVE_TAG_TRACKER.to_dict(), ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        print(f"Saved per-source tag unification report -> {tag_report_path}")
        _ACTIVE_TAG_TRACKER = None

    total_entries = entry_count + created_lsj_entries + created_morph_entries + created_corpus_entries
    print(
        f"Summary -> Kaikki entries: {entry_count:,}, +LSJ new entries: {created_lsj_entries:,}, "
        f"+Morphology new entries: {created_morph_entries:,} (new forms: {added_morph_forms:,}), "
        f"+Diorisis new entries: {created_corpus_entries:,} (new forms: {added_corpus_forms:,}), "
        f"Med./Pass. linked: {linked_mp_total:,}, Merged/removed forms: {merged_forms:,} (enriched: {enriched_forms:,})."
    )
    print(f"Done! Saved {total_entries:,} entries -> {db_path}")


def run_test_query(db_path: Path, query: str) -> None:
    conn = sqlite3.connect(db_path)
    cur = conn.cursor()
    q_clean = clean_greek_text(beta_to_unicode(query))
    q_skey = make_search_key(q_clean)

    print(f"\n=== Test Query: '{q_clean}' (search_key: '{q_skey}') ===")
    cur.execute(
        """
        SELECT e.headword, e.pos, f.form, f.tags, COALESCE(e.ko_gloss, ''), SUBSTR(COALESCE(e.lsj_defs, ''), 1, 240)
        FROM forms f
        JOIN entries e ON e.id = f.entry_id
        WHERE f.form = ? OR f.search_key = ?
        LIMIT 10
        """,
        (q_clean, q_skey),
    )
    rows = cur.fetchall()
    if not rows:
        print("No inflected form matches found.")
    else:
        for hw, pos, form, tags, ko, lsj_snip in rows:
            print(f"  {form} -> lemma: {hw} ({pos}) [{tags}]")
            if ko:
                print(f"    KO: {ko}")
            if lsj_snip:
                print(f"    LSJ: {lsj_snip.replace(chr(10), ' ')}...")

    row = cur.execute("SELECT lsj_defs FROM entries WHERE headword = ? LIMIT 1", (q_clean,)).fetchone()
    grouped = extract_lsj_grouped_defs(row[0]) if row and row[0] else []
    if grouped:
        print(f"  LSJ Semicolon-Grouped Units ({len(grouped)}): {grouped[:6]}")
    conn.close()




def _load_index_tag_labels(html_path: Path) -> dict[str, str]:
    """index.html의 CANONICAL_TAG_META에서 canonical_key(소문자) -> 최종 화면 라벨 맵을 추출합니다."""
    if not html_path.exists():
        return {}
    txt = html_path.read_text(encoding="utf-8")
    m = re.search(r"const CANONICAL_TAG_META = \{([\s\S]*?)\n\s*\};", txt)
    if not m:
        return {}
    out: dict[str, str] = {}
    for k1, k2, lbl in re.findall(r'(?:"([^"]+)"|([A-Za-z0-9_-]+)):\s*\{\s*label:\s*"([^"]+)"', m.group(1)):
        out[(k1 or k2).lower()] = lbl
    return out


def print_tag_mapping_report(
    db_path: Path = Path("ancient_greek.db"),
    html_path: Path = Path("index.html"),
    report_json_path: Path | None = None,
    top_n: int = 30,
) -> None:
    """
    출처별 원시 태그 -> 단일화 표준 태그 -> index.html 최종 표시 라벨 매핑 및
    실제 DB 매칭률/미등록 잔여 태그를 한 번에 출력합니다.
    """
    from collections import Counter

    html_labels = _load_index_tag_labels(html_path)
    eff_report_json = report_json_path or db_path.with_name(f"{db_path.stem}_tag_mapping_report.json")

    def ui_label(canon: str) -> str:
        parts = [html_labels.get(p.strip().lower(), f"(미매핑:{p.strip()})") for p in canon.split(",")]
        return " · ".join(parts)

    print("=" * 78)
    print("  Hellenikon-Lexikon 출처별 문법 태그 단일화·매칭 통합 리포트")
    print("=" * 78)

    print("\n[1] 출처별 원시 태그 -> 표준 태그 -> UI 라벨 단일화 규칙")
    print("  (A) Diorisis / Perseus 9자리 위치 코드:")
    for slot_name, slot_map in (
        ("품사(0)", {k: v for k, v in POS_NORMALIZE_MAP.items() if len(k) == 1}),
        ("인칭(1)", MORPHEUS_PERSON_MAP),
        ("수(2)", MORPHEUS_NUMBER_MAP),
        ("시제(3)", MORPHEUS_TENSE_MAP),
        ("법(4)", MORPHEUS_MOOD_MAP),
        ("태(5)", MORPHEUS_VOICE_MAP),
        ("성(6)", MORPHEUS_GENDER_MAP),
        ("격(7)", MORPHEUS_CASE_MAP),
        ("등급(8)", MORPHEUS_DEGREE_MAP),
    ):
        pairs = ", ".join(f"{k}->{v}" for k, v in slot_map.items())
        print(f"      - {slot_name:<8}: {pairs}")

    print("  (B) Perseus LSJ <gen> -> grammar_json:")
    print("      - ὁ/m   -> pos=noun, gender=masculine, article=ὁ")
    print("      - ἡ/f   -> pos=noun, gender=feminine, article=ἡ")
    print("      - τό/n  -> pos=noun, gender=neuter, article=τό")
    print("      - ὁ+ἡ   -> pos=noun, gender=common (m./f.), article=ὁ / ἡ")

    grouped_rules: dict[str, list[str]] = defaultdict(list)
    for raw_k, canon_v in WORD_TAG_MAP.items():
        if raw_k.lower() != canon_v.lower():
            grouped_rules[canon_v].append(raw_k)
    print(
        f"  (C) Kaikki / Diorisis 텍스트 / Morpheus XML 단일화 규칙 "
        f"(총 {len(WORD_TAG_MAP)}개 원시 키 -> {len(set(WORD_TAG_MAP.values()))}개 표준 태그):"
    )
    for canon_v in sorted(grouped_rules.keys(), key=lambda c: (CANONICAL_TAG_ORDER.get(c, (110, 50)), c)):
        raws = ", ".join(sorted(grouped_rules[canon_v]))
        print(f"      - [{raws}]  ==>  {canon_v}  ==>  {ui_label(canon_v)}")

    print(f"  (D) 노이즈 차단 태그 ({len(NOISE_RAW_TAGS)}종): {', '.join(sorted(NOISE_RAW_TAGS))}")

    print("\n[2] 실제 빌드 시 출처별 태그 변환 실측 통계")
    if eff_report_json.exists():
        rep = json.loads(eff_report_json.read_text(encoding="utf-8"))
        for src_name, info in (rep.get("sources") or {}).items():
            print(
                f"  • {src_name}: 변환 {info.get('transformed_total', 0):,}건 | "
                f"유지 {info.get('passthrough_total', 0):,}건 | "
                f"노이즈 제거 {info.get('dropped_total', 0):,}건"
            )
            for raw_t, can_t, cnt in (info.get("transformed") or [])[:top_n]:
                print(f"      {raw_t:<34} -> {can_t:<26} ({cnt:>9,}건)  [{ui_label(can_t)}]")
            if info.get("dropped"):
                drops = ", ".join(f"{r}({c:,})" for r, c in info["dropped"][:12])
                print(f"      [차단됨] {drops}")
        lsj_gen_rows = rep.get("lsj_gen") or []
        if lsj_gen_rows:
            print(f"  • Perseus LSJ <gen> 추출 ({sum(r[2] for r in lsj_gen_rows):,}건):")
            for r_gen, desc, cnt in lsj_gen_rows[:15]:
                print(f"      {r_gen:<18} -> {desc:<48} ({cnt:>7,}건)")
    else:
        print(f"  (아직 실측 리포트 파일이 없습니다: {eff_report_json} — 다음 빌드 시 자동 생성됩니다)")

    if not db_path.exists():
        print(f"\n[3] DB 파일이 없어 실측 감사를 건너뜁니다: {db_path}")
        return

    print(f"\n[3] 현재 DB({db_path}) vs {html_path} 최종 매칭 현황")
    conn = sqlite3.connect(str(db_path))
    gr_counts: Counter[str] = Counter()
    total_gr = 0
    for (g_str,) in conn.execute("SELECT grammar_json FROM entries WHERE grammar_json IS NOT NULL"):
        total_gr += 1
        for k in json.loads(g_str).keys():
            gr_counts[k] += 1
    print(f"  • grammar_json 보유 표제어: {total_gr:,}개")
    for k, v in gr_counts.most_common():
        print(f"      {k:<18}: {v:>8,}개")

    for table_name, sql in (
        ("forms.tags", "SELECT tags FROM forms WHERE tags IS NOT NULL"),
        ("senses.tags", "SELECT tags FROM senses WHERE tags IS NOT NULL AND tags NOT IN ('LSJ', 'Diorisis')"),
    ):
        total_tok = 0
        matched_tok = 0
        unmapped: Counter[str] = Counter()
        for (tags_str,) in conn.execute(sql):
            for t in tags_str.split(","):
                tok = t.strip()
                if not tok:
                    continue
                total_tok += 1
                if tok.lower() in html_labels:
                    matched_tok += 1
                else:
                    unmapped[tok] += 1
        pct = (matched_tok / total_tok * 100.0) if total_tok else 100.0
        print(
            f"  • {table_name:<11}: 전체 토큰 {total_tok:>10,}건 중 {matched_tok:>10,}건 매칭 "
            f"({pct:.3f}%) | 미등록 고유 {len(unmapped):,}종"
        )
        for k, v in unmapped.most_common(15):
            print(f"      [미등록] {k:<34}: {v:>7,}건")

    conn.close()
    print("=" * 78)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(
        description="Build an Ancient Greek SQLite lexicon from Kaikki.org JSONL + LSJ XML + Morphology + Diorisis v1.51."
    )
    parser.add_argument(
        "-i",
        "--input",
        type=Path,
        default=Path("kaikki.org-dictionary-AncientGreek.jsonl"),
        help="Input Kaikki JSONL path",
    )
    parser.add_argument(
        "-o",
        "--output",
        type=Path,
        default=Path("ancient_greek.db"),
        help="Output SQLite DB path",
    )
    parser.add_argument(
        "-l",
        "--lsj",
        type=Path,
        nargs="*",
        default=None,
        help="Perseus LSJ XML file(s), directory, or ZIP archive",
    )
    parser.add_argument(
        "--morph",
        type=Path,
        nargs="*",
        default=None,
        help="Morphology / lemmatizer data file(s) or directory (TSV/CSV/JSONL/JSON/XML/cruncher <NL> output)",
    )
    parser.add_argument(
        "-m",
        "--morpheus",
        type=Path,
        nargs="*",
        default=None,
        help="DiorisisCorpus1.51.zip or directory/files",
    )
    parser.add_argument(
        "-k",
        "--ko-kaikki",
        type=Path,
        nargs="*",
        default=None,
        help="Optional Korean Wiktionary dump (ko-extract.jsonl.gz)",
    )
    parser.add_argument(
        "--mp-log",
        type=Path,
        default=None,
        help="Output JSON log path for mediopassive LSJ links (default: <output_stem>_mediopassive_lsj_log.json)",
    )
    parser.add_argument(
        "-t",
        "--test",
        type=str,
        default=None,
        help="Test lookup word after building DB (e.g. 'ὁράω')",
    )
    parser.add_argument(
        "--tag-report",
        action="store_true",
        help="출처별 태그 단일화 규칙·변환 실측 통계·index.html 매칭률 리포트만 출력하고 종료",
    )
    parser.add_argument(
        "--html",
        type=Path,
        default=Path("index.html"),
        help="--tag-report 시 비교할 Lexicon index.html 경로 (기본값: index.html)",
    )
    args = parser.parse_args()

    if args.tag_report:
        print_tag_mapping_report(db_path=args.output, html_path=args.html)
        raise SystemExit(0)

    if not args.input.exists():
        raise FileNotFoundError(f"Input file not found: {args.input}")

    build_database(
        args.input,
        args.output,
        lsj_paths=args.lsj,
        morpheus_paths=args.morpheus,
        morph_db_paths=args.morph,
        ko_kaikki_paths=args.ko_kaikki,
        mp_log_path=args.mp_log,
    )

    if args.test:
        run_test_query(args.output, args.test)
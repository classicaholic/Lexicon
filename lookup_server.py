from __future__ import annotations

import argparse
import bisect
import functools
import html
import http.server
import json
import os
import re
import socketserver
import threading
import time
import unicodedata
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any, Dict, List, Sequence, Set, Tuple

DEFAULT_DATA_DIR = Path("data")
DEFAULT_HOST = "127.0.0.1"
DEFAULT_PORT = 8000
LOCAL_MORPHEUS_URL = os.environ.get("MORPHEUS_API_URL", "http://127.0.0.1:3000").rstrip("/")
MORPHEUS_WEB_URL = "https://anastrophe.uchicago.edu/morpheus"

GREEK_LETTER_RE = re.compile(r"[\u0370-\u03FF\u1F00-\u1FFF]")
LATIN_RE = re.compile(r"[A-Za-zĀĒĪŌŪȲāēīōūȳ]")
WHITESPACE_RE = re.compile(r"\s+")
TAG_STRIP_RE = re.compile(r"<[^>]+>")
MORPHEUS_LINK_RE = re.compile(
    r'<a[^>]*href=["\']?https://logeion\.uchicago\.edu/[^"\'>\s]+["\']?[^>]*>([^<]+)</a>\s*:\s*([^<\r\n]+)',
    re.IGNORECASE,
)

BETA_LETTERS = {
    "a": "α", "b": "β", "g": "γ", "d": "δ", "e": "ε", "z": "ζ",
    "h": "η", "q": "θ", "i": "ι", "k": "κ", "l": "λ", "m": "μ",
    "n": "ν", "c": "ξ", "o": "ο", "p": "π", "r": "ρ", "s": "σ",
    "j": "ς", "t": "τ", "u": "υ", "v": "ϝ", "f": "φ", "x": "χ",
    "y": "ψ", "w": "ω",
}

UNICODE_TO_BETA_BASE = {
    "α": "a", "β": "b", "γ": "g", "δ": "d", "ε": "e", "ζ": "z",
    "η": "h", "θ": "q", "ι": "i", "κ": "k", "λ": "l", "μ": "m",
    "ν": "n", "ξ": "c", "ο": "o", "π": "p", "ρ": "r", "σ": "s",
    "ς": "s", "τ": "t", "υ": "u", "φ": "f", "χ": "x", "ψ": "y",
    "ω": "w", "ϝ": "v",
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

UNICODE_TO_BETA_MARK = {
    "\u0313": ")",
    "\u0314": "(",
    "\u0301": "/",
    "\u0300": "\\",
    "\u0342": "=",
    "\u0308": "+",
    "\u0345": "|",
}

IGNORED_INFL_TAGS = {
    "pofs",
    "term",
}

WORD_TAG_MAP = {
    "pres": "present", "present": "present",
    "imperf": "imperfect", "impf": "imperfect", "imperfect": "imperfect",
    "fut": "future", "future": "future",
    "aor": "aorist", "aorist": "aorist",
    "perf": "perfect", "pf": "perfect", "perfect": "perfect",
    "plup": "pluperfect", "pluperf": "pluperfect", "pluperfect": "pluperfect",
    "futperf": "future-perfect",
    "act": "active", "active": "active",
    "mid": "middle", "middle": "middle",
    "pass": "passive", "passive": "passive",
    "mp": "mediopassive", "mid/pass": "mediopassive", "mediopassive": "mediopassive",
    "ind": "indicative", "indic": "indicative", "indicative": "indicative",
    "subj": "subjunctive", "subjunctive": "subjunctive",
    "opt": "optative", "optative": "optative",
    "imperat": "imperative", "impv": "imperative", "imperative": "imperative",
    "inf": "infinitive", "infin": "infinitive", "infinitive": "infinitive",
    "part": "participle", "ptcp": "participle", "participle": "participle",
    "1st": "first-person", "1sg": "first-person, singular", "1pl": "first-person, plural",
    "2nd": "second-person", "2sg": "second-person, singular", "2pl": "second-person, plural",
    "3rd": "third-person", "3sg": "third-person, singular", "3pl": "third-person, plural",
    "sg": "singular", "sing": "singular", "singular": "singular",
    "du": "dual", "dual": "dual",
    "pl": "plural", "plur": "plural", "plural": "plural",
    "nom": "nominative", "nominative": "nominative",
    "gen": "genitive", "genitive": "genitive",
    "dat": "dative", "dative": "dative",
    "acc": "accusative", "accusative": "accusative",
    "voc": "vocative", "vocative": "vocative",
    "masc": "masculine", "masculine": "masculine",
    "fem": "feminine", "feminine": "feminine",
    "neut": "neuter", "neuter": "neuter",
    "comp": "comparative", "compar": "comparative", "cmpr": "comparative", "comparative": "comparative",
    "superl": "superlative", "super": "superlative", "sup": "superlative", "supl": "superlative", "superlative": "superlative",
    "contr": "contracted", "uncontr": "uncontracted",
    "indeclform": "indeclinable",
    "attic": "Attic", "epic": "Epic", "ionic": "Ionic",
    "doric": "Doric", "aeolic": "Aeolic", "koine": "Koine",
    "poetic": "Poetic", "homeric": "Homeric", "byzantine": "Byzantine",
}

EXTRA_WORD_TAG_MAP = {
    "nu_movable": "movable-nu",
    "movable_nu": "movable-nu",
    "movable-nu": "movable-nu",
    "1st & 2nd": "first-declension, second-declension",
    "1st&2nd": "first-declension, second-declension",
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
    "old-attic": "Old-Attic",
    "medieval": "Medieval",
    "cypriot": "Cypriot",
    "post-classical": "post-Classical",
    "epirote": "Epirote",
    "after homer": "post-Homeric",
    "post-homeric": "post-Homeric",
    "macedonian": "Macedonian",
    "mycenaean": "Mycenaean",
    "choral-doric": "Choral-Doric",
    "in koine": "Koine",
    "in attic and koine": "Attic, Koine",
    "in poetry": "Poetic",
    "in prose": "in-prose",
    "in tragic dialect": "in-tragic-dialect",
    "in tmesis": "in-tmesis",
    "reduplication": "reduplicated",
    "variant": "alternative",
    "before-vowel": "before-vowel",
    "before a word beginning in a vowel": "before-vowel",
    "before consonants": "before-consonant",
    "before a consonant": "before-consonant",
    "before rough breathing": "before-rough-breathing",
    "before a rough breathing": "before-rough-breathing",
    "before the rough breathing": "before-rough-breathing",
    "before /h/": "before-rough-breathing",
    "used before /h/": "before-rough-breathing",
    "before smooth breathing": "before-smooth-breathing",
    "before a smooth breathing": "before-smooth-breathing",
    "before the smooth breathing": "before-smooth-breathing",
    "with rough breathing": "with-rough-breathing",
    "with smooth breathing": "with-smooth-breathing",
    "without rough breathing": "without-rough-breathing",
    "for metrical purposes": "metri-causa",
    "for meter": "metri-causa",
    "as necessary for meter": "metri-causa",
    "for the sake of meter": "metri-causa",
    "ambitransitive": "ambitransitive",
    "plural-normally": "plural-normally",
    "uncountable": "uncountable",
    "countable": "countable",
    "collective": "collective",
    "proximal": "proximal",
    "negative": "negative",
    "modal": "modal",
    "with-genitive": "with-genitive",
    "with-dative": "with-dative",
    "with-accusative": "with-accusative",
    "with-infinitive": "with-infinitive",
    "with indicative": "with-indicative",
    "with-indicative": "with-indicative",
    "with subjunctive": "with-subjunctive",
    "with-subjunctive": "with-subjunctive",
    "with optative": "with-optative",
    "with-optative": "with-optative",
    "in indirect questions": "in-indirect-questions",
    "in-indirect-questions": "in-indirect-questions",
    "of a person": "of-persons",
    "of people": "of-persons",
    "of person": "of-persons",
    "of persons": "of-persons",
    "of men": "of-men",
    "of places": "of-place",
    "of place": "of-place",
    "ellipsis": "ellipsis",
    "literally": "literally",
    "metonymically": "metonymically",
    "vulgar": "vulgar",
}

WORD_TAG_MAP.update(EXTRA_WORD_TAG_MAP)

CANONICAL_TAG_ORDER: Dict[str, Tuple[int, int]] = {
    "nominative": (20, 1), "genitive": (20, 2), "dative": (20, 3),
    "accusative": (20, 4), "vocative": (20, 5),
    "first-person": (30, 1), "second-person": (30, 2), "third-person": (30, 3),
    "singular": (40, 1), "dual": (40, 2), "plural": (40, 3),
    "masculine": (50, 1), "feminine": (50, 2), "neuter": (50, 3), "common": (50, 4),
    "present": (60, 1), "imperfect": (60, 2), "future": (60, 3), "aorist": (60, 4),
    "perfect": (60, 5), "pluperfect": (60, 6), "future-perfect": (60, 7),
    "active": (70, 1), "middle": (70, 2), "passive": (70, 3),
    "mediopassive": (70, 4), "deponent": (70, 5),
    "indicative": (80, 1), "subjunctive": (80, 2), "optative": (80, 3),
    "imperative": (80, 4), "infinitive": (80, 5), "participle": (80, 6),
    "comparative": (90, 2), "superlative": (90, 3),
    "first-declension": (100, 1), "second-declension": (100, 2), "third-declension": (100, 3),
    "indeclinable": (100, 4), "irregular": (100, 5),
    "contracted": (100, 6), "uncontracted": (100, 7),
    "movable-nu": (110, 14),
    "Attic": (120, 1), "Epic": (120, 2), "Homeric": (120, 3), "Ionic": (120, 4),
    "Doric": (120, 5), "Aeolic": (120, 6), "Koine": (120, 7), "Poetic": (120, 8),
    "Byzantine": (120, 9),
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
    "regular_conjugation": (140, 14),
    "reduplicated": (140, 15),
    "augmented": (140, 16),
    "unaugmented": (140, 17),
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
    "without-movable-nu": (115, 1),
    "before-vowel": (115, 2),
    "before-consonant": (115, 3),
    "before-rough-breathing": (115, 5),
    "before-smooth-breathing": (115, 6),
    "with-rough-breathing": (115, 7),
    "with-smooth-breathing": (115, 8),
    "without-rough-breathing": (115, 15),
    "metri-causa": (115, 14),
}


def clean_greek_text(text: str) -> str:
    if not text:
        return ""
    normed = text.strip().replace("\u2019", "'").replace("\u1FBD", "'").replace("\u02BC", "'")
    decomposed = unicodedata.normalize("NFD", normed)
    filtered = "".join(ch for ch in decomposed if ch not in ("\u0304", "\u0306"))
    return unicodedata.normalize("NFC", filtered)


def make_search_key(text: str) -> str:
    if not text:
        return ""
    decomposed = unicodedata.normalize("NFD", text.strip())
    stripped = "".join(ch for ch in decomposed if unicodedata.category(ch) != "Mn")
    return unicodedata.normalize("NFC", stripped).lower().replace("ς", "σ")


def strip_greek_diacritics(text: str) -> str:
    """Remove Greek accents/breathings while keeping lowercase letters and final sigma."""
    if not text:
        return ""
    decomposed = unicodedata.normalize("NFD", clean_greek_text(text))
    stripped = "".join(ch for ch in decomposed if unicodedata.category(ch) != "Mn")
    lowered = unicodedata.normalize("NFC", stripped).lower()
    words = [w[:-1] + "ς" if w.endswith("σ") else w for w in lowered.split(" ")]
    return " ".join(words)


GREEK_VOWELS = set("αεηιουω")
GREEK_DIPHTHONGS = {"αι", "ει", "οι", "υι", "αυ", "ευ", "ηυ", "ου"}
CIRCUMFLEX_VOWELS = set("αηιυω")
ACCENT_MARKS = {"́", "̀", "͂"}
BREATHING_MARKS = {"̓", "̔"}


def _split_greek_clusters(word: str) -> List[Dict[str, Any]]:
    nfd = unicodedata.normalize("NFD", clean_greek_text(word))
    clusters: List[Dict[str, Any]] = []
    for ch in nfd:
        if unicodedata.category(ch) == "Mn" and clusters:
            clusters[-1]["marks"].append(ch)
        else:
            clusters.append({"base": ch, "marks": []})
    return clusters


def _join_greek_clusters(clusters: Sequence[Dict[str, Any]]) -> str:
    parts: List[str] = []
    for c in clusters:
        parts.append(c["base"])
        parts.extend(c["marks"])
    return unicodedata.normalize("NFC", "".join(parts))


def generate_morpheus_accent_candidates(word: str, max_candidates: int = 12) -> List[str]:
    """Generate Ancient Greek last-3-syllable accent (and missing initial breathing) candidates for Morpheus."""
    cleaned = clean_greek_text(word)
    if not cleaned or not GREEK_LETTER_RE.search(cleaned) or " " in cleaned:
        return []

    raw_clusters = _split_greek_clusters(cleaned)
    if not raw_clusters:
        return []

    # Strip accents only, keeping breathings, iota subscript, diaeresis
    base_clusters: List[Dict[str, Any]] = [
        {"base": c["base"], "marks": [m for m in c["marks"] if m not in ACCENT_MARKS]}
        for c in raw_clusters
    ]

    # Identify syllable nuclei (single vowel or diphthong)
    nuclei: List[Tuple[int, bool]] = []  # (accent_cluster_idx, can_circumflex)
    i = 0
    n = len(base_clusters)
    while i < n:
        b1 = base_clusters[i]["base"].lower()
        if b1 in GREEK_VOWELS:
            if i + 1 < n:
                b2 = base_clusters[i + 1]["base"].lower()
                pair = b1 + b2
                if (
                    pair in GREEK_DIPHTHONGS
                    and "̈" not in base_clusters[i + 1]["marks"]
                    and "ͅ" not in base_clusters[i]["marks"]
                ):
                    nuclei.append((i + 1, True))
                    i += 2
                    continue
            can_circ = (b1 in CIRCUMFLEX_VOWELS) or ("ͅ" in base_clusters[i]["marks"])
            nuclei.append((i, can_circ))
        i += 1

    if not nuclei:
        return []

    # Prepare breathing variants (if initial vowel/diphthong/rho lacks breathing)
    breathing_variants: List[List[Dict[str, Any]]] = []
    first_base = base_clusters[0]["base"].lower()
    if first_base in GREEK_VOWELS:
        init_idx = nuclei[0][0] if nuclei and nuclei[0][0] in (0, 1) else 0
        has_breathing = any(
            m in BREATHING_MARKS
            for idx_check in range(init_idx + 1)
            for m in base_clusters[idx_check]["marks"]
        )
        if has_breathing:
            breathing_variants.append(base_clusters)
        else:
            order = ["̔", "̓"] if first_base == "υ" else ["̓", "̔"]
            for br in order:
                v = [{"base": c["base"], "marks": list(c["marks"])} for c in base_clusters]
                v[init_idx]["marks"].insert(0, br)
                breathing_variants.append(v)
    elif first_base == "ρ" and not any(m in BREATHING_MARKS for m in base_clusters[0]["marks"]):
        v = [{"base": c["base"], "marks": list(c["marks"])} for c in base_clusters]
        v[0]["marks"].insert(0, "̔")
        breathing_variants.append(v)
        breathing_variants.append(base_clusters)
    else:
        breathing_variants.append(base_clusters)

    # Last 3 syllables: antepenult, penult, ultima
    last3 = nuclei[-3:]
    # Build ordered (nucleus_idx, accent_mark) slots:
    # 1) antepenult acute, 2) penult acute, 3) ultima acute, 4) penult circumflex, 5) ultima circumflex
    accent_slots: List[Tuple[int, str]] = []
    if len(last3) == 3:
        accent_slots.append((last3[0][0], "́"))
        accent_slots.append((last3[1][0], "́"))
        accent_slots.append((last3[2][0], "́"))
        if last3[1][1]:
            accent_slots.append((last3[1][0], "͂"))
        if last3[2][1]:
            accent_slots.append((last3[2][0], "͂"))
    elif len(last3) == 2:
        accent_slots.append((last3[0][0], "́"))
        accent_slots.append((last3[1][0], "́"))
        if last3[0][1]:
            accent_slots.append((last3[0][0], "͂"))
        if last3[1][1]:
            accent_slots.append((last3[1][0], "͂"))
    else:
        accent_slots.append((last3[0][0], "́"))
        if last3[0][1]:
            accent_slots.append((last3[0][0], "͂"))

    out: List[str] = []
    seen: Set[str] = {cleaned}
    for variant in breathing_variants:
        for nuc_idx, acc in accent_slots:
            cand_clusters = [{"base": c["base"], "marks": list(c["marks"])} for c in variant]
            cand_clusters[nuc_idx]["marks"].append(acc)
            cand_str = _join_greek_clusters(cand_clusters)
            if cand_str not in seen:
                seen.add(cand_str)
                out.append(cand_str)
                if len(out) >= max_candidates:
                    return out
    return out


def beta_to_unicode(text: str) -> str:
    if not text or not LATIN_RE.search(text):
        return text

    out: List[str] = []
    upper_next = False
    pending_marks: List[str] = []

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


def unicode_to_beta(text: str) -> str:
    if not text:
        return ""
    if not GREEK_LETTER_RE.search(text):
        return text.strip()

    normed = clean_greek_text(text)
    nfd = unicodedata.normalize("NFD", normed)

    clusters: List[Dict[str, Any]] = []
    for ch in nfd:
        if unicodedata.category(ch) == "Mn" and clusters:
            clusters[-1]["marks"].append(ch)
        else:
            clusters.append({"base": ch, "marks": []})

    out: List[str] = []
    for c in clusters:
        base = c["base"]
        lower = base.lower()
        is_upper = base != lower and base == base.upper()
        beta_ch = UNICODE_TO_BETA_BASE.get(lower)
        if beta_ch is None:
            if base in ("'", "-"):
                out.append(base)
            continue

        beta_marks = "".join(UNICODE_TO_BETA_MARK.get(m, "") for m in c["marks"])
        if is_upper:
            out.append("*" + beta_marks + beta_ch)
        else:
            out.append(beta_ch + beta_marks)

    return "".join(out)


def cmos_to_greek_candidates(rom_text: str, max_candidates: int = 24) -> List[str]:
    """Convert CMOS 18th ed. (§11.120) romanized Ancient Greek into Greek lookup candidates."""
    lowered = unicodedata.normalize("NFC", rom_text.strip()).lower()
    lowered = re.sub(r"[\u2019\u02BC\u1FBD\u1FBF']", "", lowered)

    # Preserve ē and ō while stripping other accents/diacritics
    kept_chars: List[str] = []
    for ch in lowered:
        if ch in ("ē", "ō"):
            kept_chars.append(ch)
        else:
            decomp = unicodedata.normalize("NFD", ch)
            kept_chars.append("".join(c for c in decomp if unicodedata.category(c) != "Mn"))
    key = "".join(kept_chars).strip()
    if not key:
        return []

    key = re.sub(r"(^|\s)rh", r"\1r", key)
    key = re.sub(r"(^|\s)h(?=[aeēioōuy])", r"\1", key)
    key = key.replace("rrh", "ρρ")

    trigraphs = {
        "nch": ["γχ"],
    }
    digraphs = {
        "th": ["θ"], "ph": ["φ"], "ch": ["χ"], "ps": ["ψ"],
        "ng": ["γγ"], "nk": ["γκ"], "nx": ["γξ"],
        "au": ["αυ"], "eu": ["ευ", "ηυ"], "ēu": ["ηυ"], "ou": ["ου"], "ui": ["υι"],
        "ai": ["αι", "ᾳ", "α"],
        "ēi": ["ῃ", "η", "ηι"],
        "ōi": ["ῳ", "ω", "ωι"],
        "ei": ["ει", "ῃ", "η"],
        "oi": ["οι", "ῳ", "ω"],
    }
    singles = {
        "a": ["α"], "b": ["β"], "g": ["γ"], "d": ["δ"], "e": ["ε", "η"], "ē": ["η"],
        "z": ["ζ"], "i": ["ι"], "k": ["κ"], "l": ["λ"], "m": ["μ"],
        "n": ["ν"], "x": ["ξ"], "o": ["ο", "ω"], "ō": ["ω"], "p": ["π"], "r": ["ρ"],
        "s": ["σ"], "t": ["τ"], "u": ["υ"], "y": ["υ"], "w": ["ω", "ϝ"],
        "ρ": ["ρ"], " ": [" "],
    }

    partials = [""]
    idx = 0
    while idx < len(key):
        three = key[idx : idx + 3]
        two = key[idx : idx + 2]
        if three in trigraphs:
            opts = trigraphs[three]
            idx += 3
        elif two in digraphs:
            opts = digraphs[two]
            idx += 2
        else:
            ch = key[idx]
            opts = singles.get(ch, [ch] if GREEK_LETTER_RE.match(ch) else [])
            idx += 1
        if not opts:
            continue
        nxt: List[str] = []
        for p in partials:
            for o in opts:
                nxt.append(p + o)
                if len(nxt) >= max_candidates:
                    break
            if len(nxt) >= max_candidates:
                break
        partials = nxt

    out: List[str] = []
    for p in partials:
        words = [w[:-1] + "ς" if w.endswith("σ") else w for w in p.split(" ")]
        joined = " ".join(words)
        if joined and joined not in out:
            out.append(joined)
    return out


# Backward-compatible alias
ala_lc_to_greek_candidates = cmos_to_greek_candidates


def canonicalize_tags_list(raw_tags: Sequence[str]) -> List[str]:
    cleaned: List[str] = []
    seen: Set[str] = set()
    for t in raw_tags:
        tok = t.strip()
        if not tok:
            continue
        norm = WORD_TAG_MAP.get(tok.lower(), tok)
        for item in norm.split(", "):
            item_clean = item.strip()
            if item_clean and item_clean not in seen:
                seen.add(item_clean)
                cleaned.append(item_clean)

    cleaned.sort(
        key=lambda tok: (
            CANONICAL_TAG_ORDER.get(tok, CANONICAL_TAG_ORDER.get(tok.lower(), (110, 50))),
            tok,
        )
    )
    return cleaned


def _extract_mapped_tags_from_tokens(raw_tokens: Sequence[str]) -> List[str]:
    mapped_tags: List[str] = []
    for tok in raw_tokens:
        for sub in re.split(r"[/(),\s]+", tok):
            sub = sub.strip(".")
            if not sub:
                continue
            mapped = WORD_TAG_MAP.get(sub.lower())
            if mapped:
                for item in mapped.split(", "):
                    if item not in mapped_tags:
                        mapped_tags.append(item)
    return canonicalize_tags_list(mapped_tags)


def _infer_pos_from_morph_text(morph_text: str, lemma_uni: str = "") -> str:
    lower = morph_text.lower()
    if re.search(r"\b(?:pres|imperf|impf|fut|aor|pf|plpf|futperf|ind|subj|opt|imperat|impv|inf|part|ptcp)\b", lower):
        return "verb"
    if re.search(r"\b(?:comp|superl|comparative|superlative)\b", lower):
        return "adj"
    lemma_key = make_search_key(lemma_uni)
    if lemma_key.endswith(("ειος", "ικος", "ακος", "ωδης", "ιμος", "τος", "τεος", "εος", "ιος")):
        return "adj"
    if re.search(r"\b(?:nom|gen|dat|acc|voc)\b", lower) and re.search(r"\b(?:sg|du|pl)\b", lower):
        return "noun"
    return "unknown"


def _extract_infl_tags(infl_elem: ET.Element) -> List[str]:
    raw_tokens: List[str] = []
    for child in infl_elem:
        tag_name = child.tag.split("}")[-1].strip().lower()
        if tag_name in IGNORED_INFL_TAGS:
            continue
        txt = (child.text or "").strip()
        if not txt:
            continue
        txt_low = txt.lower()
        if txt_low in EXTRA_WORD_TAG_MAP:
            raw_tokens.extend(EXTRA_WORD_TAG_MAP[txt_low].split(", "))
            continue
        if txt_low in IGNORED_INFL_TAGS:
            continue
        for tok in re.split(r"[\s,;/]+", txt):
            t = tok.strip()
            if not t or t.lower() in IGNORED_INFL_TAGS:
                continue
            raw_tokens.append(t)
    return canonicalize_tags_list(raw_tokens)


def fetch_local_morpheus_matches(word: str, timeout: float = 5.0) -> List[Dict[str, Any]]:
    clean_word = clean_greek_text(word)
    if not clean_word:
        return []

    beta_word = unicode_to_beta(clean_word) if GREEK_LETTER_RE.search(clean_word) else clean_word
    if not beta_word:
        return []

    encoded_word = urllib.parse.quote(beta_word, safe="")
    url = f"{LOCAL_MORPHEUS_URL}/raw/greek/{encoded_word}"
    req = urllib.request.Request(url, headers={"Accept": "application/xml, text/xml;q=0.9, */*;q=0.8"})

    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw_xml = resp.read().decode("utf-8", errors="replace")
    except Exception:
        return []

    if not raw_xml.strip().startswith("<"):
        return []

    try:
        root = ET.fromstring(raw_xml)
    except ET.ParseError:
        return []

    grouped: Dict[Tuple[str, str], Dict[str, Any]] = {}

    for entry_elem in root.findall(".//entry"):
        dict_elem = entry_elem.find("dict")
        hdwd_beta = (dict_elem.findtext("hdwd") or "").strip() if dict_elem is not None else ""
        lemma_uni = clean_greek_text(beta_to_unicode(hdwd_beta)) if hdwd_beta else ""
        if not lemma_uni or not GREEK_LETTER_RE.search(lemma_uni):
            continue

        pofs_txt = (dict_elem.findtext("pofs") or "").strip() if dict_elem is not None else ""
        pos_norm = pofs_txt.lower() if pofs_txt else "unknown"
        dict_extra_tags: List[str] = []
        if dict_elem is not None:
            for d_field in ("gend", "decl"):
                d_val = (dict_elem.findtext(d_field) or "").strip()
                if d_val:
                    dict_extra_tags.extend(re.split(r"[\s,;/]+", d_val))

        g_key = (lemma_uni, pos_norm)
        if g_key not in grouped:
            grouped[g_key] = {
                "entry_id": f"morpheus_local_{len(grouped) + 1}",
                "headword": lemma_uni,
                "pos": pos_norm,
                "lsj_defs": "",
                "ko_gloss": "",
                "ko_lsj": "",
                "ko_wikt": "",
                "morph": [],
                "forms": [],
                "_seen_forms": set(),
            }

        item = grouped[g_key]
        infl_elems = entry_elem.findall("infl")
        if not infl_elems:
            infl_elems = [ET.Element("infl")]

        for infl_elem in infl_elems:
            infl_tags = _extract_infl_tags(infl_elem)
            if dict_extra_tags:
                existing_cats = {
                    CANONICAL_TAG_ORDER.get(t, CANONICAL_TAG_ORDER.get(t.lower(), (999, 0)))[0]
                    for t in infl_tags
                }
                for dt in canonicalize_tags_list(dict_extra_tags):
                    dt_cat = CANONICAL_TAG_ORDER.get(dt, CANONICAL_TAG_ORDER.get(dt.lower(), (999, 0)))[0]
                    if dt_cat not in existing_cats and dt not in infl_tags:
                        infl_tags.append(dt)
                infl_tags = canonicalize_tags_list(infl_tags)
            ordered_tags = infl_tags
            tag_label = ", ".join(ordered_tags) if ordered_tags else "untagged"
            f_sig = (clean_word, tag_label)
            if f_sig not in item["_seen_forms"]:
                item["_seen_forms"].add(f_sig)
                item["forms"].append({"form": clean_word, "tags": tag_label})
                if tag_label not in item["morph"]:
                    item["morph"].append(tag_label)

    out: List[Dict[str, Any]] = []
    for obj in grouped.values():
        obj.pop("_seen_forms", None)
        out.append(obj)
    return out


def fetch_morpheus_web_matches(word: str, timeout: float = 8.0) -> List[Dict[str, Any]]:
    clean_word = clean_greek_text(word)
    if not clean_word:
        return []

    beta_word = unicode_to_beta(clean_word) if GREEK_LETTER_RE.search(clean_word) else clean_word
    if not beta_word:
        return []

    query = urllib.parse.urlencode({"word": beta_word, "input": "1"})
    url = f"{MORPHEUS_WEB_URL}?{query}"
    req = urllib.request.Request(url, headers={"User-Agent": "Hellenikon-Lexicon/1.0"})

    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw_html = resp.read().decode("utf-8", errors="replace")
    except Exception:
        return []

    grouped: Dict[Tuple[str, str], Dict[str, Any]] = {}

    for lemma_raw, detail_raw in MORPHEUS_LINK_RE.findall(raw_html):
        lemma_uni = clean_greek_text(html.unescape(TAG_STRIP_RE.sub("", lemma_raw)).strip())
        detail_text = WHITESPACE_RE.sub(" ", html.unescape(TAG_STRIP_RE.sub(" ", detail_raw))).strip()
        if not lemma_uni or not GREEK_LETTER_RE.search(lemma_uni) or not detail_text:
            continue

        pos_norm = _infer_pos_from_morph_text(detail_text, lemma_uni)
        ordered_tags = _extract_mapped_tags_from_tokens(detail_text.split())
        tag_label = ", ".join(ordered_tags) if ordered_tags else detail_text

        g_key = (lemma_uni, pos_norm)
        if g_key not in grouped:
            grouped[g_key] = {
                "entry_id": f"morpheus_web_{len(grouped) + 1}",
                "headword": lemma_uni,
                "pos": pos_norm,
                "lsj_defs": "",
                "ko_gloss": "",
                "ko_lsj": "",
                "ko_wikt": "",
                "morph": [],
                "forms": [],
                "_seen_forms": set(),
            }

        item = grouped[g_key]
        f_sig = (clean_word, tag_label)
        if f_sig not in item["_seen_forms"]:
            item["_seen_forms"].add(f_sig)
            item["forms"].append({"form": clean_word, "tags": tag_label})
            if tag_label not in item["morph"]:
                item["morph"].append(tag_label)

    out: List[Dict[str, Any]] = []
    for obj in grouped.values():
        obj.pop("_seen_forms", None)
        out.append(obj)
    return out


def fetch_morpheus_matches(word: str, timeout: float = 8.0) -> List[Dict[str, Any]]:
    local_hits = fetch_local_morpheus_matches(word, timeout=min(timeout, 5.0))
    if local_hits:
        return local_hits
    return fetch_morpheus_web_matches(word, timeout=timeout)


def ping_local_morpheus(timeout: float = 2.5) -> bool:
    """내부 Morpheus Parser가 정상 응답하는지 경량 테스트 쿼리로 확인합니다."""
    try:
        hits = fetch_local_morpheus_matches("λόγος", timeout=timeout)
        return len(hits) > 0
    except Exception:
        return False


class DataShardStore:
    def __init__(self, data_dir: Path, max_cached_shards: int = 16) -> None:
        self.data_dir = data_dir
        self.max_cached_shards = max_cached_shards
        self._lock = threading.Lock()
        self._cache: Dict[str, Any] = {}
        self._cache_order: List[str] = []
        self.manifest: Dict[str, Any] = {}
        self.shard_names: List[str] = []
        self.range_bounds: List[str] = []
        self.range_shards: List[str] = []
        self.ko_overrides: Dict[str, Any] = {}
        self._load_manifest()

    def _load_manifest(self) -> None:
        m_path = self.data_dir / "manifest.json"
        if m_path.exists():
            try:
                loaded = json.loads(m_path.read_text(encoding="utf-8"))
                if isinstance(loaded, dict):
                    self.manifest = loaded
            except Exception:
                self.manifest = {}

        ko_path = self.data_dir / "ko_overrides.json"
        if ko_path.exists():
            try:
                ko = json.loads(ko_path.read_text(encoding="utf-8"))
                if isinstance(ko, dict):
                    self.ko_overrides = ko
            except Exception:
                self.ko_overrides = {}

        shards_raw = self.manifest.get("shards")
        if isinstance(shards_raw, list):
            self.shard_names = [str(s) for s in shards_raw]
        elif isinstance(shards_raw, dict):
            self.shard_names = [str(k) for k in shards_raw.keys()]

        ranges_raw = self.manifest.get("ranges")
        if isinstance(ranges_raw, list) and ranges_raw:
            first = ranges_raw[0]
            if isinstance(first, dict):
                for item in ranges_raw:
                    if isinstance(item, dict):
                        s_name = str(item.get("shard") or item.get("file") or item.get("name") or "")
                        start_k = make_search_key(str(item.get("start") or item.get("min") or ""))
                        if s_name and start_k:
                            self.range_bounds.append(start_k)
                            self.range_shards.append(s_name)
            elif isinstance(first, (list, tuple)) and len(first) >= 2:
                for item in ranges_raw:
                    if len(item) >= 2:
                        self.range_bounds.append(make_search_key(str(item[0])))
                        self.range_shards.append(str(item[1]))

        if not self.range_shards:
            for s in self.shard_names:
                if not s.startswith("_"):
                    parts = s.split("-")
                    start_k = make_search_key(parts[0])
                    if start_k:
                        self.range_bounds.append(start_k)
                        self.range_shards.append(s)

    def _get_shard(self, shard_name: str) -> Any:
        clean_name = shard_name[:-5] if shard_name.endswith(".json") else shard_name
        with self._lock:
            if clean_name in self._cache:
                self._cache_order.remove(clean_name)
                self._cache_order.append(clean_name)
                return self._cache[clean_name]

        path = self.data_dir / f"{clean_name}.json"
        if not path.exists():
            return None

        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except Exception:
            return None

        with self._lock:
            if clean_name not in self._cache:
                self._cache[clean_name] = data
                self._cache_order.append(clean_name)
                while len(self._cache_order) > self.max_cached_shards:
                    evicted = self._cache_order.pop(0)
                    self._cache.pop(evicted, None)
            return self._cache[clean_name]

    def _candidate_shards(self, clean_q: str, skey_q: str) -> List[str]:
        candidates: List[str] = []
        if len(skey_q) == 1:
            candidates.append("_len1")
        elif len(skey_q) == 2:
            candidates.append("_len2")

        if self.range_bounds and self.range_shards:
            idx = bisect.bisect_right(self.range_bounds, skey_q) - 1
            if idx >= 0:
                candidates.append(self.range_shards[idx])
            if idx + 1 < len(self.range_shards):
                candidates.append(self.range_shards[idx + 1])

        candidates.append("_misc")

        seen: Set[str] = set()
        ordered: List[str] = []
        for c in candidates:
            if c not in seen:
                seen.add(c)
                ordered.append(c)
        return ordered

    def _find_entry_across_shards(self, hw: str, preferred_pos: str = "", target_eid: Any = None) -> Dict[str, Any] | None:
        clean_hw = clean_greek_text(hw)
        skey_hw = make_search_key(clean_hw)
        if not skey_hw:
            return None
        fallback_match: Dict[str, Any] | None = None
        for s_name in self._candidate_shards(clean_hw, skey_hw):
            s_data = self._get_shard(s_name)
            if not isinstance(s_data, dict):
                continue
            for e in s_data.get("entries") or []:
                if not isinstance(e, dict):
                    continue
                if target_eid is not None and e.get("id") == target_eid:
                    return e
                e_hw = str(e.get("hw") or e.get("headword") or "")
                if clean_greek_text(e_hw) == clean_hw:
                    if preferred_pos and str(e.get("pos") or "") == preferred_pos and not e.get("fof"):
                        return e
                    if fallback_match is None:
                        fallback_match = e
        return fallback_match

    def _search_single_shard(self, shard_data: Any, clean_q: str, skey_q: str) -> List[Dict[str, Any]]:
        if not isinstance(shard_data, dict):
            return []

        raw_entries = shard_data.get("entries")
        raw_lemmas = shard_data.get("lemmas")
        raw_tags = shard_data.get("tags")
        raw_forms = shard_data.get("forms")

        entries_list: List[Dict[str, Any]] = raw_entries if isinstance(raw_entries, list) else []
        lemmas_list: List[str] = raw_lemmas if isinstance(raw_lemmas, list) else []
        lemmas_dict: Dict[str, Any] = raw_lemmas if isinstance(raw_lemmas, dict) else {}
        tags_list: List[str] = raw_tags if isinstance(raw_tags, list) else []

        entry_by_id: Dict[Any, Dict[str, Any]] = {}
        matched_entries: Dict[Any, Dict[str, Any]] = {}
        forms_by_entry: Dict[Any, List[Dict[str, str]]] = {}

        def _resolve_lemma(e: Dict[str, Any]) -> str:
            if "hw" in e and e["hw"]:
                return str(e["hw"])
            if "headword" in e and e["headword"]:
                return str(e["headword"])
            for k in ("li", "lemma_idx", "l"):
                if k in e and isinstance(e[k], int) and 0 <= e[k] < len(lemmas_list):
                    return str(lemmas_list[e[k]])
            return ""

        def _resolve_tag(t_val: Any) -> str:
            if isinstance(t_val, int) and 0 <= t_val < len(tags_list):
                return str(tags_list[t_val])
            if isinstance(t_val, str):
                return t_val
            return ""

        def _extract_senses_text(e: Dict[str, Any]) -> str:
            if e.get("lsj"):
                return str(e["lsj"])
            senses = e.get("senses")
            if isinstance(senses, list) and senses:
                parts: List[str] = []
                for s in senses[:5]:
                    if isinstance(s, dict):
                        g = s.get("g") or s.get("gloss") or s.get("def") or ""
                        if g:
                            parts.append(str(g))
                    elif isinstance(s, str) and s:
                        parts.append(s)
                if parts:
                    return " / ".join(parts)
            for k in ("defs", "def", "gloss"):
                if e.get(k):
                    return str(e[k])
            return ""

        def _attach_matched_eid(eid: Any) -> None:
            if eid in matched_entries:
                return
            if eid in entry_by_id:
                matched_entries[eid] = entry_by_id[eid]
                return
            meta = lemmas_dict.get(str(eid))
            if isinstance(meta, list) and len(meta) >= 2:
                hw_m = str(meta[0] or "")
                pos_m = str(meta[1] or "unknown")
                cross_entry = self._find_entry_across_shards(hw_m, pos_m, target_eid=eid)
                if cross_entry is not None:
                    matched_entries[eid] = cross_entry
                else:
                    matched_entries[eid] = {
                        "id": eid,
                        "hw": hw_m,
                        "pos": pos_m,
                        "gloss": str(meta[2] or "") if len(meta) > 2 else "",
                        "ko": str(meta[3] or "") if len(meta) > 3 else "",
                    }

        for idx, e in enumerate(entries_list):
            if not isinstance(e, dict):
                continue
            eid = e.get("id", idx)
            entry_by_id[eid] = e

            hw = _resolve_lemma(e)
            sk = str(e.get("sk") or e.get("search_key") or make_search_key(hw))
            if clean_greek_text(hw) == clean_q or (skey_q and sk == skey_q):
                matched_entries[eid] = e

        if isinstance(raw_forms, list):
            for f in raw_forms:
                if isinstance(f, list) and len(f) >= 3:
                    f_txt = str(f[0] or "")
                    eid = f[1]
                    tag_idx = f[2]
                    f_sk = str(f[3]) if len(f) > 3 and f[3] else make_search_key(f_txt)
                    if clean_greek_text(f_txt) == clean_q or (skey_q and f_sk == skey_q):
                        _attach_matched_eid(eid)
                        tag_str = _resolve_tag(tag_idx)
                        forms_by_entry.setdefault(eid, []).append({"form": f_txt or clean_q, "tags": tag_str})
                elif isinstance(f, dict):
                    f_txt = str(f.get("f") or f.get("form") or "")
                    f_sk = str(f.get("sk") or f.get("search_key") or make_search_key(f_txt))
                    if clean_greek_text(f_txt) == clean_q or (skey_q and f_sk == skey_q):
                        eid = f.get("eid") if "eid" in f else f.get("entry_id", f.get("e"))
                        _attach_matched_eid(eid)
                        tag_str = _resolve_tag(f.get("t") if "t" in f else f.get("tags"))
                        forms_by_entry.setdefault(eid, []).append({"form": f_txt or clean_q, "tags": tag_str})
        elif isinstance(raw_forms, dict):
            for f_key, f_val in raw_forms.items():
                if clean_greek_text(str(f_key)) == clean_q or (skey_q and make_search_key(str(f_key)) == skey_q):
                    items = f_val if isinstance(f_val, list) else [f_val]
                    for it in items:
                        if isinstance(it, dict):
                            eid = it.get("eid") if "eid" in it else it.get("entry_id", it.get("e"))
                            _attach_matched_eid(eid)
                            tag_str = _resolve_tag(it.get("t") if "t" in it else it.get("tags"))
                            forms_by_entry.setdefault(eid, []).append({"form": str(f_key), "tags": tag_str})
                        else:
                            _attach_matched_eid(it)
                            forms_by_entry.setdefault(it, []).append({"form": str(f_key), "tags": ""})

        results: List[Dict[str, Any]] = []
        for eid, e in matched_entries.items():
            hw = _resolve_lemma(e)
            pos = str(e.get("pos") or "unknown")
            f_list = forms_by_entry.get(eid, [])
            morph_list: List[str] = []
            for fi in f_list:
                if fi["tags"] and fi["tags"] not in morph_list:
                    morph_list.append(fi["tags"])

            ko_ov = self.ko_overrides.get(hw) or self.ko_overrides.get(clean_q) or {}
            ov_gloss = (ko_ov.get("ko") or ko_ov.get("ko_gloss") or "") if isinstance(ko_ov, dict) else str(ko_ov)
            ov_lsj = ko_ov.get("ko_lsj", "") if isinstance(ko_ov, dict) else ""
            ov_wikt = ko_ov.get("ko_wikt", "") if isinstance(ko_ov, dict) else ""

            results.append({
                "entry_id": eid,
                "headword": hw,
                "pos": pos,
                "lsj_defs": _extract_senses_text(e),
                "ko_gloss": ov_gloss or str(e.get("ko") or ""),
                "ko_lsj": ov_lsj or e.get("ko_lsj") or "",
                "ko_wikt": ov_wikt or str(e.get("ko_wikt") or ""),
                "morph": morph_list,
                "forms": f_list,
            })

        return results

    def lookup_static(self, clean_q: str, skey_q: str) -> List[Dict[str, Any]]:
        merged: Dict[Tuple[str, str], Dict[str, Any]] = {}
        for s_name in self._candidate_shards(clean_q, skey_q):
            shard_data = self._get_shard(s_name)
            if shard_data is None:
                continue
            hits = self._search_single_shard(shard_data, clean_q, skey_q)
            for h in hits:
                key = (h["headword"], h["pos"])
                if key not in merged:
                    merged[key] = h
                else:
                    existing = merged[key]
                    if not existing["lsj_defs"] and h["lsj_defs"]:
                        existing["lsj_defs"] = h["lsj_defs"]
                    for m in h["morph"]:
                        if m not in existing["morph"]:
                            existing["morph"].append(m)
                    existing["forms"].extend(h["forms"])
        return list(merged.values())


class LexiconLookupService:
    def __init__(self, data_dir: Path) -> None:
        self.data_dir = data_dir
        self.shards = DataShardStore(data_dir)

    def close(self) -> None:
        return None

    def lookup(self, raw_word: str, mode: str = "auto") -> Dict[str, Any]:
        t0 = time.perf_counter()
        trimmed = raw_word.strip()
        if trimmed and not GREEK_LETTER_RE.search(trimmed):
            try:
                redecoded = trimmed.encode("latin-1").decode("utf-8")
                if GREEK_LETTER_RE.search(redecoded):
                    trimmed = redecoded
            except Exception:
                pass
        if not trimmed:
            return {"word": "", "matches": [], "notice": "", "source": "empty", "elapsed_ms": 0.0}

        candidates: List[str] = []
        if mode in ("cmos", "alalc") or (
            mode == "auto" and not GREEK_LETTER_RE.search(trimmed) and LATIN_RE.search(trimmed)
        ):
            candidates = cmos_to_greek_candidates(trimmed)
        else:
            cleaned = clean_greek_text(beta_to_unicode(trimmed))
            if cleaned:
                candidates.append(cleaned)
                if cleaned.endswith("'"):
                    no_apos = cleaned[:-1]
                    if no_apos and no_apos not in candidates:
                        candidates.append(no_apos)

        seen_static_skeys: Set[str] = set()
        for cand in candidates:
            skey = make_search_key(cand)
            if skey in seen_static_skeys:
                continue
            seen_static_skeys.add(skey)
            static_hits = self.shards.lookup_static(cand, skey)
            if static_hits:
                elapsed = round((time.perf_counter() - t0) * 1000.0, 2)
                return {
                    "word": trimmed,
                    "resolved_query": cand,
                    "matches": static_hits,
                    "notice": "",
                    "source": "static_shards",
                    "elapsed_ms": elapsed,
                }

        greek_candidates: List[str] = []
        for cand in candidates:
            if GREEK_LETTER_RE.search(cand) and cand not in greek_candidates:
                greek_candidates.append(cand)

        accent_fallback_candidates: List[str] = []
        seen_accent_inputs: Set[str] = set(greek_candidates)
        for cand in greek_candidates:
            for acc_cand in generate_morpheus_accent_candidates(cand):
                if acc_cand not in seen_accent_inputs:
                    seen_accent_inputs.add(acc_cand)
                    accent_fallback_candidates.append(acc_cand)

        bare_candidates: List[str] = []
        seen_bare_inputs: Set[str] = set(seen_accent_inputs)
        for cand in greek_candidates:
            bare = strip_greek_diacritics(cand)
            if bare and GREEK_LETTER_RE.search(bare) and bare not in seen_bare_inputs:
                seen_bare_inputs.add(bare)
                bare_candidates.append(bare)
            if bare and cand and cand[0] != cand[0].lower():
                bare_cap = bare[0].upper() + bare[1:]
                if bare_cap not in seen_bare_inputs:
                    seen_bare_inputs.add(bare_cap)
                    bare_candidates.append(bare_cap)

        # 1차: 로컬 Morpheus (원본 -> 뒤 3음절 악센트·기식 자동 보정 -> 무악센트)
        local_queue: List[Tuple[str, bool]] = (
            [(c, False) for c in greek_candidates]
            + [(a, True) for a in accent_fallback_candidates]
            + [(b, True) for b in bare_candidates]
        )
        for query_cand, is_fallback in local_queue:
            local_hits = fetch_local_morpheus_matches(query_cand)
            if local_hits:
                elapsed = round((time.perf_counter() - t0) * 1000.0, 2)
                return {
                    "word": trimmed,
                    "resolved_query": query_cand,
                    "matches": local_hits,
                    "notice": f"악센트·기식을 보정한 형태({query_cand}) 기준으로 Morpheus 분석 결과를 표시했습니다." if is_fallback else "",
                    "source": "morpheus_local_or_web",
                    "elapsed_ms": elapsed,
                }

        # 2차: 웹 Morpheus 폴백 (원본 악센트 -> 무악센트 폴백)
        for query_cand, is_accentless in (
            [(c, False) for c in greek_candidates] + [(b, True) for b in bare_candidates]
        ):
            web_hits = fetch_morpheus_web_matches(query_cand)
            if web_hits:
                elapsed = round((time.perf_counter() - t0) * 1000.0, 2)
                return {
                    "word": trimmed,
                    "resolved_query": query_cand,
                    "matches": web_hits,
                    "notice": "악센트·기식을 제외한 철자 기준으로 Morpheus 분석 결과를 표시했습니다." if is_accentless else "",
                    "source": "morpheus_local_or_web",
                    "elapsed_ms": elapsed,
                }

        elapsed = round((time.perf_counter() - t0) * 1000.0, 2)
        return {
            "word": trimmed,
            "matches": [],
            "notice": "",
            "source": "not_found",
            "elapsed_ms": elapsed,
        }


class ThreadingHTTPServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True


class LexiconRequestHandler(http.server.SimpleHTTPRequestHandler):
    service: LexiconLookupService

    def _send_json(self, status_code: int, payload: Dict[str, Any]) -> None:
        raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status_code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.end_headers()
        self.wfile.write(raw)

    def do_OPTIONS(self) -> None:
        self.send_response(204)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.end_headers()

    def do_GET(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path in ("/api/health", "/morpheus/health", "/health"):
            local_ok = ping_local_morpheus(timeout=2.5)
            self._send_json(
                200,
                {
                    "status": "ok" if local_ok else "degraded",
                    "local_morpheus_ok": local_ok,
                    "morpheus_ok": local_ok,
                    "data_dir": str(self.service.data_dir),
                    "local_morpheus_url": LOCAL_MORPHEUS_URL,
                    "morpheus_web_fallback": True,
                },
            )
            return

        if parsed.path in ("/api/lookup", "/morpheus/lookup"):
            qs = urllib.parse.parse_qs(parsed.query)
            ping_flag = ((qs.get("ping") or [""])[0]).strip().lower()
            if ping_flag in ("1", "true", "yes"):
                local_ok = ping_local_morpheus(timeout=2.5)
                self._send_json(
                    200,
                    {
                        "status": "ok" if local_ok else "degraded",
                        "ping": True,
                        "local_morpheus_ok": local_ok,
                        "morpheus_ok": local_ok,
                        "local_morpheus_url": LOCAL_MORPHEUS_URL,
                    },
                )
                return

            word = (qs.get("word") or [""])[0]
            mode = (qs.get("mode") or ["auto"])[0]
            result = self.service.lookup(word, mode=mode)
            self._send_json(200, result)
            return

        super().do_GET()


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Hellenikon-Lexikon 서버 (data/ 샤드 조회 + Morpheus 조회)"
    )
    parser.add_argument(
        "--data-dir", type=Path, default=DEFAULT_DATA_DIR, help="Static DB 샤드 디렉터리 (기본값: data)"
    )
    parser.add_argument(
        "--host", type=str, default=DEFAULT_HOST, help=f"바인딩 호스트 (기본값: {DEFAULT_HOST})"
    )
    parser.add_argument(
        "--port", type=int, default=DEFAULT_PORT, help=f"바인딩 포트 (기본값: {DEFAULT_PORT})"
    )
    parser.add_argument(
        "--static-dir", type=Path, default=Path("."), help="웹 파일 서빙 디렉터리 (기본값: 현재 디렉터리)"
    )
    args = parser.parse_args()

    if not args.data_dir.exists():
        raise FileNotFoundError(f"data 디렉터리를 찾을 수 없습니다: {args.data_dir}")

    service = LexiconLookupService(args.data_dir)
    handler_cls = functools.partial(LexiconRequestHandler, directory=str(args.static_dir))
    LexiconRequestHandler.service = service  # type: ignore[attr-defined]

    server = ThreadingHTTPServer((args.host, args.port), handler_cls)
    print(
        f"Hellenikon-Lexikon lookup_server 실행 중 -> http://{args.host}:{args.port} "
        f"(local_morpheus: {LOCAL_MORPHEUS_URL}, data: {args.data_dir})"
    )

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\n서버를 종료합니다...")
    finally:
        server.server_close()
        service.close()


if __name__ == "__main__":
    main()
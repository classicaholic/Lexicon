from __future__ import annotations

import argparse
import csv
import json
import re
import shutil
import sqlite3
import subprocess
import sys
import time
import unicodedata
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import importlib.util


def _resolve_companion_script(script_dir: Path, base_name: str, preferred_names: Sequence[str] = ()) -> Path:
    """1_build_grc_dict.py 등 숫자 접두어가 붙은 스크립트와 기본 파일명을 모두 자동 탐지합니다."""
    for name in (*preferred_names, base_name):
        cand = script_dir / name
        if cand.is_file():
            return cand
    matches = sorted(script_dir.glob(f"*_{base_name}"))
    if matches:
        return matches[0]
    raise FileNotFoundError(
        f"연동 스크립트를 찾을 수 없습니다 ({', '.join((*preferred_names, base_name))}) in {script_dir}"
    )


def _load_build_module():
    script_dir = Path(__file__).resolve().parent
    build_script = _resolve_companion_script(
        script_dir,
        "build_grc_dict.py",
        preferred_names=("1_build_grc_dict.py",),
    )
    spec = importlib.util.spec_from_file_location("grc_build_module", str(build_script))
    if spec is None or spec.loader is None:
        raise ImportError(f"모듈을 불러올 수 없습니다: {build_script}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, build_script


_BUILD_MOD, _BUILD_SCRIPT_PATH = _load_build_module()
clean_greek_text = _BUILD_MOD.clean_greek_text
make_search_key = _BUILD_MOD.make_search_key
print_tag_mapping_report = _BUILD_MOD.print_tag_mapping_report

SKIP_AUTO_DIRS = {".git", "data", "__pycache__", ".venv", "venv", "node_modules"}
WHITESPACE_RE = re.compile(r"\s+")
INNER_TAG_RE = re.compile(r"⟪/?[^⟫]+⟫")
TIERED_LSJ_PREFIXES = ("[[1,", "[[2,", "[[3,", "[[4,")
GREEK_ALPHA = "αβγδεζηθικλμνξοπρστυφχψω"
GREEK_ORDER = {ch: idx for idx, ch in enumerate(GREEK_ALPHA)}


# =============================================================================
# 1. 스마트 SQLite 안전 백업 (WAL 포함 + 번역 감소/손상 DB 덮어쓰기 자동 차단)
# =============================================================================
def _inspect_db_counts(db_path: Path) -> Tuple[int, int, int]:
    """(entries_count, translated_entries_count, translated_senses_count) 반환."""
    if not db_path.exists():
        return (0, 0, 0)
    conn = sqlite3.connect(str(db_path), timeout=30.0)
    try:
        cur = conn.cursor()
        entries_cnt = cur.execute("SELECT COUNT(*) FROM entries").fetchone()[0]
        entry_cols = {r[1] for r in cur.execute("PRAGMA table_info(entries)").fetchall()}
        ko_parts = []
        for c in ("ko_gloss", "ko_lsj", "ko_wikt", "user_note"):
            if c in entry_cols:
                ko_parts.append(f"({c} IS NOT NULL AND TRIM({c}) != '')")
        tr_entries = (
            cur.execute(f"SELECT COUNT(*) FROM entries WHERE {' OR '.join(ko_parts)}").fetchone()[0]
            if ko_parts
            else 0
        )
        sense_cols = {r[1] for r in cur.execute("PRAGMA table_info(senses)").fetchall()}
        tr_senses = (
            cur.execute(
                "SELECT COUNT(*) FROM senses WHERE ko_gloss IS NOT NULL AND TRIM(ko_gloss) != ''"
            ).fetchone()[0]
            if "ko_gloss" in sense_cols
            else 0
        )
        return (entries_cnt, tr_entries, tr_senses)
    except Exception:
        return (0, 0, 0)
    finally:
        conn.close()


def safe_sqlite_backup(src_db: Path, bak_db: Path, overwrite: bool = False) -> bool:
    """
    SQLite 온라인 백업 API로 WAL 미반영 데이터까지 포함해 단일 파일로 백업합니다.
    - 기존 백업이 있을 때 현재 DB가 정상이면서 한국어 번역이 같거나 늘어났다면 자동으로 최신 백업으로 갱신
      (직전 백업은 <bak_stem>_prev.db로 1세대 안전 보관).
    - 현재 DB의 표제어나 번역 수가 기존 백업보다 크게 줄어든 손상/누락 빌드 상태라면
      --overwrite-backup 없이는 기존 백업을 보호합니다.
    """
    if not src_db.exists():
        print(f"[안내] 기존 DB({src_db})가 없어 백업 단계를 건너뜁니다.")
        return bak_db.exists()

    if bak_db.exists() and not overwrite:
        src_e, src_ko, src_sko = _inspect_db_counts(src_db)
        bak_e, bak_ko, bak_sko = _inspect_db_counts(bak_db)

        if src_e < int(bak_e * 0.8) or (src_ko + src_sko) < (bak_ko + bak_sko):
            print(
                f"[보호] 현재 DB({src_e:,} 표제어, 번역 {src_ko:,}/{src_sko:,})가 "
                f"기존 백업({bak_e:,} 표제어, 번역 {bak_ko:,}/{bak_sko:,})보다 작아 "
                f"기존 백업({bak_db})을 그대로 보존합니다."
            )
            return True

        prev_bak = bak_db.with_name(f"{bak_db.stem}_prev{bak_db.suffix}")
        shutil.copy2(bak_db, prev_bak)
        print(
            f"[1/6] 현재 DB에 최신 번역이 확인되어 백업을 갱신합니다 "
            f"(직전 백업 보관 -> {prev_bak.name}): {src_db} -> {bak_db}"
        )
    else:
        print(f"[1/6] 안전한 SQLite 백업 생성 중 (WAL 포함): {src_db} -> {bak_db}")

    tmp_bak = bak_db.with_suffix(".db.tmp")
    src_conn = sqlite3.connect(str(src_db), timeout=30.0)
    dst_conn = sqlite3.connect(str(tmp_bak), timeout=30.0)
    try:
        with dst_conn:
            src_conn.backup(dst_conn)
    finally:
        dst_conn.close()
        src_conn.close()

    tmp_bak.replace(bak_db)
    size_mb = bak_db.stat().st_size / (1024 * 1024)
    print(f"  -> 백업 완료: {bak_db} ({size_mb:.1f} MB)")
    return True


# =============================================================================
# 2. 기존 한국어 번역어 자동 이관 (import_ko_translations 통합)
# =============================================================================
def _norm_text(text: Optional[str]) -> str:
    if not text:
        return ""
    s = unicodedata.normalize("NFC", str(text)).strip().lower()
    return WHITESPACE_RE.sub(" ", s)


def _is_tiered_ko_lsj(val: Optional[str]) -> bool:
    if not val:
        return False
    return val.strip().startswith(TIERED_LSJ_PREFIXES)


def _ensure_ko_columns(conn: sqlite3.Connection) -> None:
    cur = conn.cursor()
    entry_cols = {row[1] for row in cur.execute("PRAGMA table_info(entries)").fetchall()}
    for col in ("ko_gloss", "ko_lsj", "ko_wikt", "user_note"):
        if col not in entry_cols:
            cur.execute(f"ALTER TABLE entries ADD COLUMN {col} TEXT")

    sense_cols = {row[1] for row in cur.execute("PRAGMA table_info(senses)").fetchall()}
    if "ko_gloss" not in sense_cols:
        cur.execute("ALTER TABLE senses ADD COLUMN ko_gloss TEXT")
    conn.commit()


def _load_db_snapshot(
    conn: sqlite3.Connection,
) -> Tuple[Dict[int, Dict[str, Any]], Dict[int, List[Dict[str, Any]]]]:
    cur = conn.cursor()
    entry_cols = {row[1] for row in cur.execute("PRAGMA table_info(entries)").fetchall()}
    ko_gloss_col = (
        "ko_gloss"
        if "ko_gloss" in entry_cols
        else ("custom_gloss" if "custom_gloss" in entry_cols else "NULL")
    )
    ko_lsj_col = "ko_lsj" if "ko_lsj" in entry_cols else "NULL"
    ko_wikt_col = "ko_wikt" if "ko_wikt" in entry_cols else "NULL"
    note_col = "user_note" if "user_note" in entry_cols else "NULL"
    etym_col = "etymology" if "etymology" in entry_cols else "NULL"
    lsj_col = "lsj_defs" if "lsj_defs" in entry_cols else "NULL"

    entries: Dict[int, Dict[str, Any]] = {}
    for row in cur.execute(
        f"""
        SELECT id, headword, search_key, pos, is_form_of,
               {etym_col}, {lsj_col}, {ko_gloss_col}, {ko_lsj_col}, {ko_wikt_col}, {note_col}
        FROM entries
        ORDER BY id ASC
        """
    ).fetchall():
        eid, hw, sk, pos, fof, etym, lsj_defs, ko_gloss, ko_lsj, ko_wikt, user_note = row
        entries[eid] = {
            "id": eid,
            "headword": hw,
            "search_key": sk,
            "pos": pos,
            "is_form_of": int(fof or 0),
            "etym": _norm_text(etym)[:100],
            "lsj_sig": _norm_text(INNER_TAG_RE.sub("", lsj_defs or ""))[:140],
            "ko_gloss": (ko_gloss or "").strip(),
            "ko_lsj": (ko_lsj or "").strip(),
            "ko_wikt": (ko_wikt or "").strip(),
            "user_note": (user_note or "").strip(),
        }

    sense_cols = {row[1] for row in cur.execute("PRAGMA table_info(senses)").fetchall()}
    s_ko_col = "ko_gloss" if "ko_gloss" in sense_cols else "NULL"
    senses_by_eid: Dict[int, List[Dict[str, Any]]] = defaultdict(list)
    for sid, eid, order_idx, gloss, s_ko, tags in cur.execute(
        f"""
        SELECT id, entry_id, sense_order, gloss, {s_ko_col}, tags
        FROM senses
        ORDER BY entry_id ASC, sense_order ASC, id ASC
        """
    ).fetchall():
        senses_by_eid[eid].append(
            {
                "id": sid,
                "order": order_idx,
                "gloss": (gloss or "").strip(),
                "norm_gloss": _norm_text(gloss),
                "tags": _norm_text(tags),
                "ko_gloss": (s_ko or "").strip(),
            }
        )

    return entries, senses_by_eid


def _entry_gloss_set(senses: List[Dict[str, Any]]) -> set[str]:
    return {
        s["norm_gloss"]
        for s in senses
        if s["norm_gloss"] and s["tags"] not in ("lsj", "diorisis")
    }


def _match_homograph_group(
    src_eids: List[int],
    dst_eids: List[int],
    src_entries: Dict[int, Dict[str, Any]],
    src_senses: Dict[int, List[Dict[str, Any]]],
    dst_entries: Dict[int, Dict[str, Any]],
    dst_senses: Dict[int, List[Dict[str, Any]]],
) -> List[Tuple[int, int]]:
    if len(src_eids) == 1 and len(dst_eids) == 1:
        return [(src_eids[0], dst_eids[0])]

    pairs: List[Tuple[int, int]] = []
    used_dst: set[int] = set()
    remaining_src: List[int] = []
    dst_gloss_sets = {d: _entry_gloss_set(dst_senses.get(d, [])) for d in dst_eids}

    for s_eid in src_eids:
        s_gset = _entry_gloss_set(src_senses.get(s_eid, []))
        s_ent = src_entries[s_eid]
        best_d: Optional[int] = None
        best_score = 0.0

        for d_eid in dst_eids:
            if d_eid in used_dst:
                continue
            d_gset = dst_gloss_sets[d_eid]
            d_ent = dst_entries[d_eid]
            score = 0.0

            if s_gset and d_gset:
                overlap = len(s_gset & d_gset)
                if overlap > 0:
                    score += 10.0 * (overlap / max(len(s_gset), len(d_gset)))
            if s_ent["lsj_sig"] and d_ent["lsj_sig"] and s_ent["lsj_sig"] == d_ent["lsj_sig"]:
                score += 5.0
            if s_ent["etym"] and d_ent["etym"] and s_ent["etym"] == d_ent["etym"]:
                score += 3.0

            if score > best_score:
                best_score = score
                best_d = d_eid

        if best_d is not None and best_score > 0.0:
            pairs.append((s_eid, best_d))
            used_dst.add(best_d)
        else:
            remaining_src.append(s_eid)

    remaining_dst = [d for d in dst_eids if d not in used_dst]
    for s_eid, d_eid in zip(remaining_src, remaining_dst):
        pairs.append((s_eid, d_eid))

    return pairs


def _pick_field_value(
    src_val: str,
    dst_val: str,
    *,
    only_missing: bool,
    is_lsj: bool = False,
) -> str:
    if not src_val:
        return dst_val
    if not dst_val:
        return src_val
    if is_lsj:
        if _is_tiered_ko_lsj(src_val) and not _is_tiered_ko_lsj(dst_val):
            return src_val
        if _is_tiered_ko_lsj(dst_val) and not _is_tiered_ko_lsj(src_val):
            return dst_val
    if only_missing:
        return dst_val
    return src_val


def migrate_korean_translations(
    src_db: Path,
    dst_db: Path,
    *,
    only_missing: bool = False,
    dry_run: bool = False,
    unmatched_log: Optional[Path] = None,
) -> Dict[str, int]:
    if not src_db.exists():
        raise FileNotFoundError(f"백업(원본) DB를 찾을 수 없습니다: {src_db}")
    if not dst_db.exists():
        raise FileNotFoundError(f"대상 DB를 찾을 수 없습니다: {dst_db}")
    if src_db.resolve() == dst_db.resolve():
        raise ValueError("원본 DB와 대상 DB 경로가 동일합니다.")

    src_conn = sqlite3.connect(str(src_db), timeout=30.0)
    dst_conn = sqlite3.connect(str(dst_db), timeout=30.0)
    _ensure_ko_columns(dst_conn)

    print(f"  원본 백업 DB 로딩 중: {src_db}")
    src_entries, src_senses = _load_db_snapshot(src_conn)
    src_conn.close()

    print(f"  대상 신규 DB 로딩 중: {dst_db}")
    dst_entries, dst_senses = _load_db_snapshot(dst_conn)

    translated_src_ids: List[int] = []
    for eid, ent in src_entries.items():
        has_entry_ko = bool(ent["ko_gloss"] or ent["ko_lsj"] or ent["ko_wikt"] or ent["user_note"])
        has_sense_ko = any(s["ko_gloss"] for s in src_senses.get(eid, []))
        if has_entry_ko or has_sense_ko:
            translated_src_ids.append(eid)

    src_by_exact: Dict[Tuple[str, str, int], List[int]] = defaultdict(list)
    for eid in translated_src_ids:
        e = src_entries[eid]
        src_by_exact[(e["headword"], e["pos"], e["is_form_of"])].append(eid)

    dst_by_exact: Dict[Tuple[str, str, int], List[int]] = defaultdict(list)
    dst_by_hw_pos: Dict[Tuple[str, str], List[int]] = defaultdict(list)
    dst_by_sk_pos: Dict[Tuple[str, str, int], List[int]] = defaultdict(list)
    for eid, e in dst_entries.items():
        dst_by_exact[(e["headword"], e["pos"], e["is_form_of"])].append(eid)
        dst_by_hw_pos[(e["headword"], e["pos"])].append(eid)
        dst_by_sk_pos[(e["search_key"], e["pos"], e["is_form_of"])].append(eid)

    matched_pairs: List[Tuple[int, int]] = []
    matched_src_set: set[int] = set()
    used_dst_global: set[int] = set()

    for key, s_eids in src_by_exact.items():
        d_eids = dst_by_exact.get(key)
        if not d_eids:
            continue
        for s_eid, d_eid in _match_homograph_group(
            s_eids, d_eids, src_entries, src_senses, dst_entries, dst_senses
        ):
            matched_pairs.append((s_eid, d_eid))
            matched_src_set.add(s_eid)
            used_dst_global.add(d_eid)

    unmatched_records: List[Dict[str, Any]] = []
    for s_eid in translated_src_ids:
        if s_eid in matched_src_set:
            continue
        se = src_entries[s_eid]
        cand_dst = [
            d for d in dst_by_hw_pos.get((se["headword"], se["pos"]), [])
            if d not in used_dst_global
        ]
        if not cand_dst:
            cand_dst = [
                d for d in dst_by_sk_pos.get((se["search_key"], se["pos"], se["is_form_of"]), [])
                if d not in used_dst_global
            ]
        if cand_dst:
            pairs = _match_homograph_group(
                [s_eid], cand_dst, src_entries, src_senses, dst_entries, dst_senses
            )
            if pairs:
                _, d_eid = pairs[0]
                matched_pairs.append((s_eid, d_eid))
                matched_src_set.add(s_eid)
                used_dst_global.add(d_eid)
                continue

        unmatched_records.append(
            {
                "src_id": s_eid,
                "headword": se["headword"],
                "pos": se["pos"],
                "is_form_of": se["is_form_of"],
                "ko_gloss": se["ko_gloss"],
                "ko_lsj": se["ko_lsj"],
                "ko_wikt": se["ko_wikt"],
                "user_note": se["user_note"],
            }
        )

    entry_updates: List[Tuple[Optional[str], Optional[str], Optional[str], Optional[str], int]] = []
    sense_updates: List[Tuple[str, int]] = []

    stats = {
        "src_translated_entries": len(translated_src_ids),
        "matched_entries": len(matched_pairs),
        "unmatched_entries": len(unmatched_records),
        "updated_entries": 0,
        "migrated_ko_gloss": 0,
        "migrated_ko_lsj": 0,
        "migrated_ko_lsj_tiered": 0,
        "migrated_ko_wikt": 0,
        "migrated_user_note": 0,
        "updated_senses": 0,
    }

    for s_eid, d_eid in matched_pairs:
        se = src_entries[s_eid]
        de = dst_entries[d_eid]

        new_ko_gloss = _pick_field_value(se["ko_gloss"], de["ko_gloss"], only_missing=only_missing)
        new_ko_lsj = _pick_field_value(se["ko_lsj"], de["ko_lsj"], only_missing=only_missing, is_lsj=True)
        new_ko_wikt = _pick_field_value(se["ko_wikt"], de["ko_wikt"], only_missing=only_missing)
        new_note = _pick_field_value(se["user_note"], de["user_note"], only_missing=only_missing)

        if (
            new_ko_gloss != de["ko_gloss"]
            or new_ko_lsj != de["ko_lsj"]
            or new_ko_wikt != de["ko_wikt"]
            or new_note != de["user_note"]
        ):
            entry_updates.append(
                (
                    new_ko_gloss or None,
                    new_ko_lsj or None,
                    new_ko_wikt or None,
                    new_note or None,
                    d_eid,
                )
            )
            stats["updated_entries"] += 1
            if new_ko_gloss and new_ko_gloss != de["ko_gloss"]:
                stats["migrated_ko_gloss"] += 1
            if new_ko_lsj and new_ko_lsj != de["ko_lsj"]:
                stats["migrated_ko_lsj"] += 1
                if _is_tiered_ko_lsj(new_ko_lsj):
                    stats["migrated_ko_lsj_tiered"] += 1
            if new_ko_wikt and new_ko_wikt != de["ko_wikt"]:
                stats["migrated_ko_wikt"] += 1
            if new_note and new_note != de["user_note"]:
                stats["migrated_user_note"] += 1

        s_list = [s for s in src_senses.get(s_eid, []) if s["ko_gloss"]]
        d_list = dst_senses.get(d_eid, [])
        if not s_list or not d_list:
            continue

        d_by_gt: Dict[Tuple[str, str], List[Dict[str, Any]]] = defaultdict(list)
        d_by_g: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
        d_by_order: Dict[int, Dict[str, Any]] = {}
        for ds in d_list:
            d_by_gt[(ds["norm_gloss"], ds["tags"])].append(ds)
            d_by_g[ds["norm_gloss"]].append(ds)
            d_by_order[ds["order"]] = ds

        used_d_sids: set[int] = set()
        for ss in s_list:
            target_ds: Optional[Dict[str, Any]] = None
            for cand in d_by_gt.get((ss["norm_gloss"], ss["tags"]), []):
                if cand["id"] not in used_d_sids:
                    target_ds = cand
                    break
            if target_ds is None:
                for cand in d_by_g.get(ss["norm_gloss"], []):
                    if cand["id"] not in used_d_sids:
                        target_ds = cand
                        break
            if target_ds is None and len(src_senses.get(s_eid, [])) == len(d_list):
                cand = d_by_order.get(ss["order"])
                if cand and cand["id"] not in used_d_sids and cand["tags"] not in ("lsj", "diorisis"):
                    target_ds = cand

            if target_ds is None:
                continue
            used_d_sids.add(target_ds["id"])
            final_s_ko = _pick_field_value(ss["ko_gloss"], target_ds["ko_gloss"], only_missing=only_missing)
            if final_s_ko and final_s_ko != target_ds["ko_gloss"]:
                sense_updates.append((final_s_ko, target_ds["id"]))
                stats["updated_senses"] += 1

    if not dry_run:
        cur = dst_conn.cursor()
        if entry_updates:
            cur.executemany(
                """
                UPDATE entries
                SET ko_gloss = ?, ko_lsj = ?, ko_wikt = ?, user_note = ?
                WHERE id = ?
                """,
                entry_updates,
            )
        if sense_updates:
            cur.executemany("UPDATE senses SET ko_gloss = ? WHERE id = ?", sense_updates)
        dst_conn.commit()

    dst_conn.close()

    if unmatched_records and unmatched_log is not None:
        unmatched_log.parent.mkdir(parents=True, exist_ok=True)
        unmatched_log.write_text(
            json.dumps(unmatched_records, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        print(f"  미매칭 백업 항목 로그 저장됨 -> {unmatched_log} ({len(unmatched_records):,}건)")

    mode_tag = "[DRY-RUN] " if dry_run else ""
    print(
        f"  -> {mode_tag}번역어 이관 완료: 매칭 {stats['matched_entries']:,}/{stats['src_translated_entries']:,}개 "
        f"(미매칭 {stats['unmatched_entries']:,}개) | "
        f"ko_gloss={stats['migrated_ko_gloss']:,}, ko_lsj={stats['migrated_ko_lsj']:,} "
        f"(계층형 {stats['migrated_ko_lsj_tiered']:,}), ko_wikt={stats['migrated_ko_wikt']:,}, "
        f"senses={stats['updated_senses']:,}"
    )
    return stats


# =============================================================================
# 3. 출처별 문법 태그 통합 기준표 수집 · CSV 내보내기 · how.html 자동 갱신
# =============================================================================
TAG_CATEGORY_NAMES: Dict[int, str] = {
    10: "품사·파생",
    20: "격 (Case)",
    30: "인칭 (Person)",
    40: "수 (Number)",
    50: "성 (Gender)",
    60: "시제·상 (Tense/Aspect)",
    70: "태 (Voice)",
    80: "법 (Mood)",
    90: "등급 (Degree)",
    100: "곡용·축약",
    110: "용법·지배격",
    115: "음운·기식·운율",
    120: "방언·시대",
    130: "명사·형용사 어미",
    140: "동사 활용 유형",
}

MORPHEUS_XML_PATTERNS = {
    "nu_movable", "movable_nu", "1st & 2nd", "1st&2nd",
    "ew_pr", "aw_pr", "ow_pr", "ath_h_aor", "ath_w_aor", "ath_u_aor",
    "root_aor", "aor1", "aor2", "perf1", "perf2",
    "fut_liquid", "fut_attic", "fut_doric", "reg_conj", "irreg_conj", "irreg_decl",
    "mi_verb", "numi_verb", "w_contract", "a_contract", "e_contract", "o_contract",
    "indeclform",
}

NOISE_TAG_REASONS: Dict[str, str] = {
    "table-tags": "Wiktionary 변화표 메타 구분용 내부 태그",
    "inflection-template": "Wiktionary 굴절표 템플릿 식별자",
    "class": "Wiktionary 표 내부 분류용 태그",
    "romanization": "라틴 문자 전사 행 식별용 (별도 CMOS 변환 사용)",
    "canonical": "표제어 기본 표기 중복 행 식별자",
    "term": "Morpheus XML 내부 어형 메타 노드",
    "pofs": "Morpheus XML 품사 필드 (entries.pos로 분리 저장)",
    "no-table-tags": "Wiktionary 변화표 누락 표시 내부 태그",
    "empty-gloss": "Wiktionary 빈 뜻풀이 내부 표지",
    "error-unknown-tag": "Kaikki 파서 미인식 태그 오류 표지",
    "error-unrecognized-form": "Kaikki 파서 미인식 어형 오류 표지",
    "greek": "고대 그리스어 전용 사전에서 중복되는 언어명 표지",
    "no-gloss": "Wiktionary 뜻풀이 누락 표시 내부 태그",
    "ancient-greek": "고대 그리스어 전용 사전에서 중복되는 언어명 표지",
    "in dictionaries?": "Wiktionary 편집자의 미확정 질문형 주석 노이즈",
}


def _load_server_extra_word_map(script_dir: Path) -> Dict[str, str]:
    """lookup_server.py가 존재하면 EXTRA_WORD_TAG_MAP을 읽어 Morpheus XML 규칙까지 포함합니다."""
    try:
        srv_path = _resolve_companion_script(
            script_dir,
            "lookup_server.py",
            preferred_names=("5_lookup_server.py", "lookup_server.py"),
        )
    except FileNotFoundError:
        return {}

    try:
        spec = importlib.util.spec_from_file_location("grc_lookup_server_mod", str(srv_path))
        if spec is None or spec.loader is None:
            return {}
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        extra = getattr(mod, "EXTRA_WORD_TAG_MAP", None)
        return dict(extra) if isinstance(extra, dict) else {}
    except Exception:
        return {}


def collect_tag_unification_table(
    index_html_path: Path = Path("index.html"),
) -> Tuple[List[Dict[str, Any]], List[Tuple[str, str]], List[str]]:
    """
    1_build_grc_dict.py + lookup_server.py + index.html을 조합해
    출처별 원시 태그 -> 표준 태그 -> 최종 UI 라벨/툴팁 통합 테이블과 노이즈 차단 목록을 생성합니다.
    """
    if not index_html_path.exists():
        raise FileNotFoundError(f"Lexicon index.html 파일을 찾을 수 없습니다: {index_html_path}")

    idx_text = index_html_path.read_text(encoding="utf-8")
    m_meta = re.search(r"const CANONICAL_TAG_META = \{([\s\S]*?)\n\s*\};", idx_text)
    m_tt = re.search(r"const TAG_TOOLTIPS = \{([\s\S]*?)\n\s*\};", idx_text)
    if not m_meta or not m_tt:
        raise ValueError(f"index.html에서 CANONICAL_TAG_META 또는 TAG_TOOLTIPS를 찾지 못했습니다: {index_html_path}")

    meta_by_key: Dict[str, Tuple[str, int, int]] = {}
    for k1, k2, lbl, cat, sub in re.findall(
        r'(?:"([^"]+)"|([A-Za-z0-9_-]+)):\s*\{\s*label:\s*"([^"]+)",\s*cat:\s*(\d+),\s*sub:\s*(\d+)\s*\}',
        m_meta.group(1),
    ):
        meta_by_key[(k1 or k2).lower()] = (lbl, int(cat), int(sub))

    tooltips_by_label: Dict[str, str] = dict(re.findall(r'"([^"]+)":\s*"([^"]+)"', m_tt.group(1)))

    script_dir = Path(__file__).resolve().parent
    srv_extra = _load_server_extra_word_map(script_dir)

    groups: Dict[str, Dict[str, Any]] = {}

    def ensure_group(lbl: str, cat: int, sub: int) -> Dict[str, Any]:
        if lbl not in groups:
            groups[lbl] = {
                "label": lbl,
                "cat_id": cat,
                "sub_id": sub,
                "category": TAG_CATEGORY_NAMES.get(cat, "기타"),
                "canonical": [],
                "wikt": [],
                "diorisis": [],
                "morpheus": [],
                "lsj": [],
                "tooltip": tooltips_by_label.get(lbl, ""),
            }
        elif (cat, sub) < (groups[lbl]["cat_id"], groups[lbl]["sub_id"]):
            groups[lbl]["cat_id"] = cat
            groups[lbl]["sub_id"] = sub
            groups[lbl]["category"] = TAG_CATEGORY_NAMES.get(cat, "기타")
        return groups[lbl]

    def add_uniq(lst: List[str], val: str) -> None:
        if val and val not in lst:
            lst.append(val)

    # 1) 모든 표준 태그 등록
    all_canon = set(_BUILD_MOD.CANONICAL_TAG_ORDER.keys())
    for v in _BUILD_MOD.WORD_TAG_MAP.values():
        for part in v.split(","):
            if part.strip():
                all_canon.add(part.strip())

    for c in sorted(all_canon):
        info = meta_by_key.get(c.lower())
        if not info:
            continue
        lbl, cat, sub = info
        g = ensure_group(lbl, cat, sub)
        add_uniq(g["canonical"], c)

    # 2) Kaikki / 텍스트 / Morpheus XML 매핑 분류
    combined_word_map = dict(_BUILD_MOD.WORD_TAG_MAP)
    for k, v in srv_extra.items():
        combined_word_map.setdefault(k, v)

    for raw_k, canon_v in combined_word_map.items():
        parts = [p.strip() for p in canon_v.split(",") if p.strip()]
        is_compound = len(parts) > 1
        for p in parts:
            info = meta_by_key.get(p.lower())
            if not info:
                continue
            lbl, cat, sub = info
            g = ensure_group(lbl, cat, sub)
            disp = f"{raw_k}*" if is_compound else raw_k
            if raw_k in MORPHEUS_XML_PATTERNS or (cat in (130, 140) and "_" in raw_k):
                add_uniq(g["morpheus"], disp)
            else:
                add_uniq(g["wikt"], disp)
                if raw_k in srv_extra and (cat in (130, 140) or raw_k in ("1st & 2nd", "1st&2nd")):
                    add_uniq(g["morpheus"], disp)

    # 3) Diorisis 9자리 위치 코드
    for slot_label, smap in (
        ("인칭", _BUILD_MOD.MORPHEUS_PERSON_MAP),
        ("수", _BUILD_MOD.MORPHEUS_NUMBER_MAP),
        ("시제", _BUILD_MOD.MORPHEUS_TENSE_MAP),
        ("법", _BUILD_MOD.MORPHEUS_MOOD_MAP),
        ("태", _BUILD_MOD.MORPHEUS_VOICE_MAP),
        ("성", _BUILD_MOD.MORPHEUS_GENDER_MAP),
        ("격", _BUILD_MOD.MORPHEUS_CASE_MAP),
        ("등급", _BUILD_MOD.MORPHEUS_DEGREE_MAP),
    ):
        for code_ch, canon_v in smap.items():
            info = meta_by_key.get(canon_v.lower())
            if info:
                lbl, cat, sub = info
                g = ensure_group(lbl, cat, sub)
                add_uniq(g["diorisis"], f"{slot_label}:{code_ch}")

    # 4) Perseus LSJ <gen> 규칙
    for canon_v, raw_desc in (
        ("masculine", "<gen> ὁ / m."),
        ("feminine", "<gen> ἡ / f."),
        ("neuter", "<gen> τό / n."),
        ("common", "<gen> ὁ, ἡ"),
    ):
        info = meta_by_key.get(canon_v.lower())
        if info:
            lbl, cat, sub = info
            g = ensure_group(lbl, cat, sub)
            add_uniq(g["lsj"], raw_desc)

    for g in groups.values():
        if not (g["wikt"] or g["diorisis"] or g["morpheus"] or g["lsj"]):
            for c in g["canonical"]:
                add_uniq(g["wikt"], c)

    sorted_groups = sorted(groups.values(), key=lambda g: (g["cat_id"], g["sub_id"], g["label"]))
    categories: List[str] = []
    for g in sorted_groups:
        if g["category"] not in categories:
            categories.append(g["category"])

    noise_rows: List[Tuple[str, str]] = [
        (tag, NOISE_TAG_REASONS.get(tag, "내부 템플릿·오류 노이즈 태그"))
        for tag in sorted(_BUILD_MOD.NOISE_RAW_TAGS)
    ]

    return sorted_groups, noise_rows, categories


def export_tag_mapping_csv(
    csv_path: Path,
    index_html_path: Path = Path("index.html"),
) -> Tuple[int, int]:
    """
    출처별 문법 태그 통합 기준표와 차단 노이즈 태그를 UTF-8-SIG(BOM) CSV로 내보냅니다.
    (macOS Numbers 및 Excel에서 한글·그리스어 깨짐 없이 즉시 열람 가능)
    """
    sorted_groups, noise_rows, _ = collect_tag_unification_table(index_html_path=index_html_path)
    csv_path.parent.mkdir(parents=True, exist_ok=True)

    with csv_path.open("w", encoding="utf-8-sig", newline="") as f:
        writer = csv.writer(f)
        writer.writerow([
            "구분",
            "분류",
            "최종 UI 라벨",
            "표준 태그",
            "Wiktionary(Kaikki)",
            "Diorisis 9자리",
            "Morpheus XML",
            "Perseus LSJ",
            "툴팁/차단 설명",
        ])
        for g in sorted_groups:
            writer.writerow([
                "표준 통합",
                g["category"],
                g["label"],
                ", ".join(g["canonical"]),
                ", ".join(g["wikt"]),
                ", ".join(g["diorisis"]),
                ", ".join(g["morpheus"]),
                ", ".join(g["lsj"]),
                g["tooltip"],
            ])
        for tag, reason in noise_rows:
            writer.writerow([
                "노이즈 차단",
                "차단 태그",
                "(노출 안 함)",
                "",
                tag,
                "",
                "",
                "",
                reason,
            ])

    print(
        f"태그 통합 기준표 CSV 내보내기 완료 -> {csv_path} "
        f"(표준 통합 {len(sorted_groups):,}개 + 노이즈 차단 {len(noise_rows):,}개)"
    )
    return len(sorted_groups), len(noise_rows)


def _greek_sort_key(pair: Tuple[str, str]) -> Tuple[Tuple[int, ...], str, str]:
    sk = make_search_key(pair[0])
    letters = tuple(GREEK_ORDER.get(ch, 99) for ch in sk if ch in GREEK_ORDER)
    return (letters, pair[0], pair[1])


def _format_js_pairs_array(var_name: str, pairs: Sequence[Tuple[str, str]], per_line: int = 4) -> str:
    if not pairs:
        return f"const {var_name} = [];"
    lines: List[str] = [f"const {var_name} = ["]
    for i in range(0, len(pairs), per_line):
        chunk = pairs[i : i + per_line]
        encoded_items = [
            f"[{json.dumps(mp, ensure_ascii=False)}, {json.dumps(act, ensure_ascii=False)}]"
            for mp, act in chunk
        ]
        suffix = "," if (i + per_line) < len(pairs) else ""
        lines.append("        " + ", ".join(encoded_items) + suffix)
    lines.append("      ];")
    return "\n".join(lines)


def _format_js_rows_array(var_name: str, rows: Sequence[Any]) -> str:
    if not rows:
        return f"const {var_name} = [];"
    lines: List[str] = [f"const {var_name} = ["]
    for idx, row in enumerate(rows):
        comma = "," if idx + 1 < len(rows) else ""
        lines.append("        " + json.dumps(row, ensure_ascii=False) + comma)
    lines.append("      ];")
    return "\n".join(lines)


def update_how_html(
    log_path: Path = Path("ancient_greek_mediopassive_lsj_log.json"),
    how_path: Path = Path("how.html"),
    index_html_path: Optional[Path] = Path("index.html"),
) -> Dict[str, int]:
    """
    how.html의 두 영역을 최신 데이터 기준으로 자동 갱신합니다.
    1) 중간·수동태 LSJ 연결 목록(log_path 존재 시): 본문 건수 + 접이식 목록 + JS 배열
    2) 출처별 문법 태그 통합 기준표 & 노이즈 차단 목록(index_html_path 존재 시):
       본문 건수 + 분류 필터 + 접이식 목록 + JS 배열
    """
    if not how_path.exists():
        raise FileNotFoundError(f"how.html 파일을 찾을 수 없습니다: {how_path}")

    html_text = how_path.read_text(encoding="utf-8")
    result: Dict[str, int] = {
        "total": 0,
        "mp_branch": 0,
        "active_copy": 0,
        "tag_rows": 0,
        "noise_rows": 0,
    }

    # (A) 중간·수동태 LSJ 연결 목록 갱신
    if log_path.exists():
        payload = json.loads(log_path.read_text(encoding="utf-8"))
        mp_records = payload.get("mp_branch_extracted") or []
        act_records = payload.get("active_full_copied") or []

        mp_pairs: List[Tuple[str, str]] = sorted(
            [
                (str(r.get("headword") or "").strip(), str(r.get("source_active_headword") or "").strip())
                for r in mp_records
                if r.get("headword") and r.get("source_active_headword")
            ],
            key=_greek_sort_key,
        )
        act_pairs: List[Tuple[str, str]] = sorted(
            [
                (str(r.get("headword") or "").strip(), str(r.get("source_active_headword") or "").strip())
                for r in act_records
                if r.get("headword") and r.get("source_active_headword")
            ],
            key=_greek_sort_key,
        )

        mp_count = len(mp_pairs)
        act_count = len(act_pairs)
        total_count = mp_count + act_count

        desc_re = re.compile(
            r"(중간·수동태 표제어\s*)\d+(개에 대응하는 LSJ 능동태 표제어를 찾아,\s*그중\s*)\d+"
            r"(개는 LSJ의 능동태 표제어 하위의 중간·수동태 분기 항목을 추출하여 연결하고,\s*분기 표시가 없는\s*)\d+"
            r"(개는 대응하는 능동태 항목 전체를 연결했습니다\.)"
        )
        html_text, n_desc = desc_re.subn(
            lambda m: f"{m.group(1)}{total_count}{m.group(2)}{mp_count}{m.group(3)}{act_count}{m.group(4)}",
            html_text,
            count=1,
        )
        if n_desc != 1:
            raise ValueError("how.html 본문에서 중간·수동태 건수 설명 문장을 찾지 못했습니다.")

        html_text, n_sum1 = re.subn(
            r"(중간·수동태 분기 추출 연결 목록 \()\d+(개\))",
            lambda m: f"{m.group(1)}{mp_count}{m.group(2)}",
            html_text,
            count=1,
        )
        html_text, n_sum2 = re.subn(
            r"(능동태 항목 전체 연결 목록 \()\d+(개\))",
            lambda m: f"{m.group(1)}{act_count}{m.group(2)}",
            html_text,
            count=1,
        )
        if n_sum1 != 1 or n_sum2 != 1:
            raise ValueError("how.html에서 중간·수동태 <summary> 제목 건수 영역을 찾지 못했습니다.")

        html_text, n_cnt1 = re.subn(
            r'(<span class="voice-count-status" id="mpBranchCount">)\d+(개 항목</span>)',
            lambda m: f"{m.group(1)}{mp_count}{m.group(2)}",
            html_text,
            count=1,
        )
        html_text, n_cnt2 = re.subn(
            r'(<span class="voice-count-status" id="activeCopyCount">)\d+(개 항목</span>)',
            lambda m: f"{m.group(1)}{act_count}{m.group(2)}",
            html_text,
            count=1,
        )
        if n_cnt1 != 1 or n_cnt2 != 1:
            raise ValueError("how.html에서 voice-count-status 건수 표시 요소를 찾지 못했습니다.")

        mp_js_block = _format_js_pairs_array("MP_BRANCH_PAIRS", mp_pairs, per_line=4)
        act_js_block = _format_js_pairs_array("ACTIVE_COPY_PAIRS", act_pairs, per_line=4)

        html_text, n_arr1 = re.subn(
            r"const MP_BRANCH_PAIRS = \[[\s\S]*?\n\s*\];",
            lambda _: mp_js_block,
            html_text,
            count=1,
        )
        html_text, n_arr2 = re.subn(
            r"const ACTIVE_COPY_PAIRS = \[[\s\S]*?\n\s*\];",
            lambda _: act_js_block,
            html_text,
            count=1,
        )
        if n_arr1 != 1 or n_arr2 != 1:
            raise ValueError("how.html에서 MP_BRANCH_PAIRS 또는 ACTIVE_COPY_PAIRS 배열을 찾지 못했습니다.")

        result["total"] = total_count
        result["mp_branch"] = mp_count
        result["active_copy"] = act_count
    else:
        print(f"  [안내] 중간·수동태 로그 파일이 없어 해당 목록 갱신은 건너뜁니다: {log_path}")

    # (B) 출처별 문법 태그 통합 기준표 & 노이즈 차단 목록 갱신
    if (
        index_html_path is not None
        and index_html_path.exists()
        and "const TAG_UNIFICATION_ROWS = [" in html_text
    ):
        sorted_groups, noise_rows, categories = collect_tag_unification_table(
            index_html_path=index_html_path
        )
        js_tag_rows = []
        for g in sorted_groups:
            srcs = []
            if g["wikt"]:
                srcs.append(["Wikt", ", ".join(g["wikt"])])
            if g["diorisis"]:
                srcs.append(["Diorisis", ", ".join(g["diorisis"])])
            if g["morpheus"]:
                srcs.append(["Morpheus", ", ".join(g["morpheus"])])
            if g["lsj"]:
                srcs.append(["LSJ", ", ".join(g["lsj"])])
            js_tag_rows.append([
                g["category"],
                g["label"],
                ", ".join(g["canonical"]),
                srcs,
                g["tooltip"],
            ])
        js_noise_rows = [[t, rsn] for t, rsn in noise_rows]

        tag_cnt = len(js_tag_rows)
        noise_cnt = len(js_noise_rows)

        html_text, _ = re.subn(
            r"(출처별로 상이한 원시 문법 태그는\s*)\d+(개의 표준 표시 라벨로 단일화하여 툴팁 설명과 함께 제공하고,\s*내부 템플릿·오류 태그\s*)\d+(종은 빌드 단계에서 차단합니다\.)",
            lambda m: f"{m.group(1)}{tag_cnt}{m.group(2)}{noise_cnt}{m.group(3)}",
            html_text,
            count=1,
        )
        html_text, _ = re.subn(
            r"(출처별 문법 태그 통합 기준표 \()\d+(개\))",
            lambda m: f"{m.group(1)}{tag_cnt}{m.group(2)}",
            html_text,
            count=1,
        )
        html_text, _ = re.subn(
            r"(제외\(차단\) 노이즈 태그 목록 \()\d+(개\))",
            lambda m: f"{m.group(1)}{noise_cnt}{m.group(2)}",
            html_text,
            count=1,
        )
        html_text, _ = re.subn(
            r'(<span class="voice-count-status" id="tagMapCount">)\d+(개 항목</span>)',
            lambda m: f"{m.group(1)}{tag_cnt}{m.group(2)}",
            html_text,
            count=1,
        )
        html_text, _ = re.subn(
            r'(<span class="voice-count-status" id="tagNoiseCount">)\d+(개 항목</span>)',
            lambda m: f"{m.group(1)}{noise_cnt}{m.group(2)}",
            html_text,
            count=1,
        )
        cat_opts_html = "\n".join(
            f'                    <option value="{c}">{c}</option>' for c in categories
        )
        html_text, _ = re.subn(
            r'(<select class="tag-cat-select" id="tagCatSelect" aria-label="문법 분류 필터">\s*<option value="">전체 분류</option>\n)([\s\S]*?)(\n\s*</select>)',
            lambda m: f"{m.group(1)}{cat_opts_html}{m.group(3)}",
            html_text,
            count=1,
        )
        tag_js_block = _format_js_rows_array("TAG_UNIFICATION_ROWS", js_tag_rows)
        noise_js_block = _format_js_rows_array("TAG_NOISE_ROWS", js_noise_rows)
        html_text, n_tarr = re.subn(
            r"const TAG_UNIFICATION_ROWS = \[[\s\S]*?\n\s*\];",
            lambda _: tag_js_block,
            html_text,
            count=1,
        )
        html_text, n_narr = re.subn(
            r"const TAG_NOISE_ROWS = \[[\s\S]*?\n\s*\];",
            lambda _: noise_js_block,
            html_text,
            count=1,
        )
        if n_tarr != 1 or n_narr != 1:
            raise ValueError("how.html에서 TAG_UNIFICATION_ROWS 또는 TAG_NOISE_ROWS 배열을 찾지 못했습니다.")

        result["tag_rows"] = tag_cnt
        result["noise_rows"] = noise_cnt

    how_path.write_text(html_text, encoding="utf-8")
    summary_parts = []
    if result["total"]:
        summary_parts.append(
            f"중간·수동태 {result['total']:,}개(분기 {result['mp_branch']:,} + 전체 {result['active_copy']:,})"
        )
    if result["tag_rows"]:
        summary_parts.append(
            f"문법 태그 통합 {result['tag_rows']:,}개 + 노이즈 차단 {result['noise_rows']:,}개"
        )
    print(f"  -> {how_path} 업데이트 완료: " + (" | ".join(summary_parts) if summary_parts else "변경 없음"))
    return result


# =============================================================================
# 4. 입력 소스 자동 탐지 및 실행 파이프라인
# =============================================================================
def _run_cmd(cmd: List[str], step_label: str) -> None:
    print(f"\n{step_label}")
    print("  실행 명령:", " ".join(cmd))
    t0 = time.perf_counter()
    subprocess.run(cmd, check=True)
    elapsed = time.perf_counter() - t0
    print(f"  -> 완료 ({elapsed:.1f}초)")


def _iter_candidate_entries(root: Path = Path(".")) -> List[Path]:
    items: List[Path] = []
    for p in sorted(root.iterdir()):
        if p.name.startswith(".") or p.name in SKIP_AUTO_DIRS:
            continue
        items.append(p)
        if p.is_dir():
            for sub in sorted(p.iterdir()):
                if sub.name.startswith(".") or sub.name in SKIP_AUTO_DIRS:
                    continue
                items.append(sub)
    return items


def _auto_detect_kaikki(entries: List[Path]) -> Optional[Path]:
    preferred = [
        "kaikki.org-dictionary-ancientgreek.jsonl",
        "kaikki.org-dictionary-ancientgreek.jsonl.gz",
    ]
    for pref in preferred:
        for p in entries:
            if p.is_file() and p.name.lower() == pref:
                return p
    for p in entries:
        low = p.name.lower()
        if p.is_file() and "kaikki" in low and "greek" in low and (low.endswith(".jsonl") or low.endswith(".jsonl.gz")):
            return p
    return None


def _auto_detect_lsj(entries: List[Path]) -> List[Path]:
    found: List[Path] = []
    seen: set[Path] = set()

    def add(p: Path) -> None:
        rp = p.resolve()
        if rp not in seen:
            seen.add(rp)
            found.append(p)

    for p in entries:
        low = p.name.lower()
        if p.is_file() and (
            ("lexica" in low and low.endswith(".zip"))
            or ("lsj" in low and (low.endswith(".xml") or low.endswith(".zip")))
        ):
            add(p)
        elif p.is_dir() and low in ("lsj", "lexica", "lexica-master"):
            add(p)

    if len(found) > 1:
        dirs = [p for p in found if p.is_dir()]
        if dirs:
            non_dup = [
                p for p in found
                if p.is_dir() or not any(d.name.lower() == p.stem.lower() for d in dirs)
            ]
            if non_dup:
                found = non_dup
    return found


def _dir_has_corpus_files(d: Path) -> bool:
    for sub in d.rglob("*"):
        if sub.is_file() and not sub.name.startswith(".") and sub.suffix.lower() in (".xml", ".json", ".jsonl", ".tsv", ".csv", ".txt", ".gz"):
            return True
    return False


def _auto_detect_diorisis(entries: List[Path]) -> List[Path]:
    found: List[Path] = []
    seen: set[Path] = set()
    for p in entries:
        low = p.name.lower()
        if "diorisis" not in low:
            continue
        if p.is_file() and low.endswith((".zip", ".xml", ".json", ".jsonl", ".tsv", ".csv", ".gz")):
            rp = p.resolve()
            if rp not in seen:
                seen.add(rp)
                found.append(p)
        elif p.is_dir() and "version" not in low and "backup" not in low and _dir_has_corpus_files(p):
            rp = p.resolve()
            if rp not in seen:
                seen.add(rp)
                found.append(p)
    if len(found) > 1:
        dirs = [p for p in found if p.is_dir()]
        if dirs:
            non_dup = [
                p for p in found
                if p.is_dir() or not any(d.name.lower() == p.stem.lower() for d in dirs)
            ]
            if non_dup:
                found = non_dup
    return found


def _auto_detect_ko_kaikki(entries: List[Path]) -> List[Path]:
    found: List[Path] = []
    seen: set[Path] = set()
    for p in entries:
        low = p.name.lower()
        if p.is_file() and (
            low.startswith("ko-extract") or ("ko" in low and "wikt" in low)
        ) and (low.endswith(".jsonl") or low.endswith(".jsonl.gz")):
            rp = p.resolve()
            if rp not in seen:
                seen.add(rp)
                found.append(p)
    return found


def verify_sample_words(db_path: Path, data_dir: Path, words: List[str]) -> None:
    print(f"\n=== 검증 결과 ({db_path} & {data_dir}) ===")
    conn = sqlite3.connect(str(db_path))
    cur = conn.cursor()

    total_entries = cur.execute("SELECT COUNT(*) FROM entries").fetchone()[0]
    total_lsj = cur.execute("SELECT COUNT(*) FROM entries WHERE lsj_defs IS NOT NULL AND TRIM(lsj_defs) != ''").fetchone()[0]
    total_forms = cur.execute("SELECT COUNT(*) FROM forms").fetchone()[0]
    total_ko = cur.execute("SELECT COUNT(*) FROM entries WHERE ko_gloss IS NOT NULL AND TRIM(ko_gloss) != ''").fetchone()[0]
    print(
        f"[DB 요약] entries={total_entries:,} | lsj_defs={total_lsj:,} | "
        f"forms={total_forms:,} | ko_gloss={total_ko:,}"
    )

    manifest_path = data_dir / "manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8")) if manifest_path.exists() else {}

    for raw_w in words:
        w = clean_greek_text(raw_w)
        sk = make_search_key(w)
        print(f"\n[검증 어형] {w} (search_key: {sk})")
        rows = cur.execute(
            """
            SELECT e.id, e.headword, e.pos, e.is_form_of, COALESCE(e.grammar_json, ''),
                   f.form, COALESCE(f.tags, ''),
                   CASE WHEN e.ko_lsj IS NOT NULL AND TRIM(e.ko_lsj) != '' THEN 'Y' ELSE '-' END,
                   CASE WHEN e.ko_gloss IS NOT NULL AND TRIM(e.ko_gloss) != '' THEN 'Y' ELSE '-' END
            FROM forms f
            JOIN entries e ON e.id = f.entry_id
            WHERE f.search_key = ?
            ORDER BY e.is_form_of ASC, e.id ASC
            LIMIT 12
            """,
            (sk,),
        ).fetchall()
        if not rows:
            print("  (DB forms 매칭 없음)")
        for eid, hw, pos, fof, g_json, form, tags, has_lsj_ko, has_gloss_ko in rows:
            gr_str = f" | gr={g_json}" if g_json else ""
            print(
                f"  - id={eid:<6} {hw} ({pos}, fof={fof}) | form={form} | tags=[{tags}] "
                f"| ko_lsj={has_lsj_ko}, ko_gloss={has_gloss_ko}{gr_str}"
            )

    if manifest:
        print(
            f"\n[Manifest] entries={manifest.get('entries', 0):,}, "
            f"forms={manifest.get('forms', 0):,}, "
            f"shards={len(manifest.get('shards', []))}개, "
            f"updated_at={manifest.get('updated_at', '')}"
        )
    conn.close()


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Hellenikon-Lexikon 통합 원샷 파이프라인 (스마트 백업 -> DB 빌드 -> 한국어 번역어 이관 -> [선택] Gemini 보충 번역 -> 샤드 내보내기 -> how.html 갱신 -> 검증)"
    )
    parser.add_argument("-i", "--input", type=Path, default=None, help="Kaikki JSONL 경로 (미지정 시 자동 탐색)")
    parser.add_argument("-l", "--lsj", type=Path, nargs="*", default=None, help="Perseus LSJ XML/폴더/ZIP 경로 (예: lexica-master.zip)")
    parser.add_argument("-m", "--morpheus", type=Path, nargs="*", default=None, help="Diorisis Corpus ZIP/폴더/파일 경로")
    parser.add_argument("--morph", type=Path, nargs="*", default=None, help="추가 형태소 데이터 경로")
    parser.add_argument("-k", "--ko-kaikki", type=Path, nargs="*", default=None, help="한국어 Wiktionary 덤프 경로")
    parser.add_argument("--allow-missing-sources", action="store_true", help="LSJ 또는 Diorisis 원본을 찾지 못해도 빌드를 강행")
    parser.add_argument("-d", "--db", type=Path, default=Path("ancient_greek.db"), help="출력 SQLite DB 경로 (기본값: ancient_greek.db)")
    parser.add_argument("--backup", type=Path, default=Path("ancient_greek_bak.db"), help="백업 DB 경로 (기본값: ancient_greek_bak.db)")
    parser.add_argument("--overwrite-backup", action="store_true", help="검증 없이 현재 DB로 백업 파일 강제 덮어쓰기")
    parser.add_argument("--skip-backup", action="store_true", help="백업 생성 단계 건너뛰기")
    parser.add_argument("--skip-build", action="store_true", help="1_build_grc_dict.py 실행 건너뛰기")
    parser.add_argument("--skip-import-ko", action="store_true", help="백업 DB에서 한국어 번역어 이관 단계 건너뛰기")
    parser.add_argument("--only-missing-ko", action="store_true", help="번역어 이관 시 대상 DB가 비어 있는 항목만 채우기")
    parser.add_argument("--fill-ko", action="store_true", help="이관 후 fill_ko_gloss.py로 미번역 항목 추가 번역 실행")
    parser.add_argument("--fill-limit", type=int, default=None, help="--fill-ko 사용 시 최대 처리 표제어 수")
    parser.add_argument("--fill-model", type=str, default=None, help="--fill-ko 사용 시 Gemini 모델명")
    parser.add_argument("-o", "--out", type=Path, default=Path("data"), help="Static DB 샤드 출력 디렉터리 (기본값: data)")
    parser.add_argument("--max-mb", type=float, default=1.0, help="샤드 목표 최대 크기(MB, 기본값: 1.0)")
    parser.add_argument("--skip-export", action="store_true", help="export_lexicon.py 실행 건너뛰기")
    parser.add_argument("--how-html", type=Path, default=Path("how.html"), help="중간·수동태 연결 목록을 갱신할 how.html 경로")
    parser.add_argument("--index-html", type=Path, default=Path("index.html"), help="태그 감사 시 비교할 index.html 경로")
    parser.add_argument("--skip-how-update", action="store_true", help="how.html 자동 갱신 건너뛰기")
    parser.add_argument("--verify", type=str, nargs="*", default=["κάλλιστον", "μείζων", "ἄριστος"], help="완료 후 검증할 테스트 어형 목록")
    # 단독 실행 편의 옵션 (별도 소형 스크립트 불필요)
    parser.add_argument("--tag-report", action="store_true", help="출처별 태그 단일화·매칭 리포트만 출력하고 종료")
    parser.add_argument("--tag-csv", type=Path, default=None, help="출처별 문법 태그 통합 기준표 CSV 내보내기 경로 (예: tag_mapping.csv)")
    parser.add_argument("--only-how", action="store_true", help="how.html(중간·수동태 목록 + 문법 태그 기준표)만 즉시 갱신하고 종료")
    parser.add_argument("--only-import-ko", action="store_true", help="백업 DB에서 한국어 번역어만 이관하고 종료")
    args = parser.parse_args()

    if args.tag_csv is not None:
        export_tag_mapping_csv(csv_path=args.tag_csv, index_html_path=args.index_html)
        return

    if args.tag_report:
        print_tag_mapping_report(db_path=args.db, html_path=args.index_html)
        return

    if args.only_how:
        mp_log_file = args.db.with_name(f"{args.db.stem}_mediopassive_lsj_log.json")
        update_how_html(
            log_path=mp_log_file,
            how_path=args.how_html,
            index_html_path=args.index_html,
        )
        return

    if args.only_import_ko:
        migrate_korean_translations(
            args.backup,
            args.db,
            only_missing=args.only_missing_ko,
            dry_run=False,
            unmatched_log=Path("unmatched_ko_backup.json"),
        )
        return

    script_dir = Path(__file__).resolve().parent
    py = sys.executable

    # 1. 스마트 안전 백업
    has_backup = args.backup.exists()
    if not args.skip_backup:
        has_backup = safe_sqlite_backup(args.db, args.backup, overwrite=args.overwrite_backup)

    # 2. DB 재빌드
    if not args.skip_build:
        scanned = _iter_candidate_entries(Path("."))
        kaikki_path = args.input or _auto_detect_kaikki(scanned)
        if not kaikki_path or not kaikki_path.exists():
            raise FileNotFoundError(
                "Kaikki JSONL 입력 파일을 찾지 못했습니다. `-i <파일경로>` 옵션으로 지정해 주세요."
            )

        lsj_paths = args.lsj if args.lsj is not None else _auto_detect_lsj(scanned)
        diorisis_paths = args.morpheus if args.morpheus is not None else _auto_detect_diorisis(scanned)
        ko_kaikki_paths = args.ko_kaikki if args.ko_kaikki is not None else _auto_detect_ko_kaikki(scanned)

        print("\n[입력 소스 탐지 결과]")
        print(f"  • Kaikki JSONL : {kaikki_path}")
        print(f"  • Perseus LSJ  : {', '.join(str(p) for p in lsj_paths) if lsj_paths else '(없음)'}")
        print(f"  • Diorisis     : {', '.join(str(p) for p in diorisis_paths) if diorisis_paths else '(없음)'}")
        print(f"  • Extra Morph  : {', '.join(str(p) for p in (args.morph or [])) if args.morph else '(없음)'}")
        print(f"  • Ko Wiktionary: {', '.join(str(p) for p in ko_kaikki_paths) if ko_kaikki_paths else '(없음)'}")

        missing_core = []
        if not lsj_paths:
            missing_core.append("Perseus LSJ (-l lexica-master.zip 등)")
        if not diorisis_paths:
            missing_core.append("Diorisis Corpus (-m DiorisisCorpus1.51.zip 등)")
        if missing_core and not args.allow_missing_sources:
            raise FileNotFoundError(
                "필수 원본 소스가 자동 탐지되지 않아 빌드를 중단했습니다: "
                + ", ".join(missing_core)
                + "\n직접 경로를 옵션(-l / -m)으로 지정하거나, 의도적으로 제외하려면 --allow-missing-sources를 추가하세요."
            )

        build_cmd = [py, str(_BUILD_SCRIPT_PATH), "-i", str(kaikki_path), "-o", str(args.db)]
        if lsj_paths:
            build_cmd.extend(["-l", *[str(p) for p in lsj_paths]])
        if args.morph:
            build_cmd.extend(["--morph", *[str(p) for p in args.morph]])
        if diorisis_paths:
            build_cmd.extend(["-m", *[str(p) for p in diorisis_paths]])
        if ko_kaikki_paths:
            build_cmd.extend(["-k", *[str(p) for p in ko_kaikki_paths]])

        _run_cmd(build_cmd, f"[2/6] {_BUILD_SCRIPT_PATH.name} 실행 (전체 태그 단일화·등급 전파·중복 병합 포함)")

    # 3. 기존 한국어 번역어 이관
    if not args.skip_import_ko:
        if has_backup and args.backup.exists():
            print(f"\n[3/6] 백업 DB({args.backup})에서 기존 한국어 번역어 이관 중...")
            migrate_korean_translations(
                args.backup,
                args.db,
                only_missing=args.only_missing_ko,
                dry_run=False,
                unmatched_log=Path("unmatched_ko_backup.json"),
            )
        else:
            print("\n[3/6] 백업 DB가 없어 번역어 이관 단계를 건너뜁니다.")

    # 4. 선택: Gemini 추가 번역
    if args.fill_ko:
        fill_script = _resolve_companion_script(
            script_dir, "fill_ko_gloss.py", preferred_names=("4_fill_ko_gloss.py", "3_fill_ko_gloss.py")
        )
        fill_cmd = [py, str(fill_script), "-d", str(args.db)]
        if args.fill_limit is not None:
            fill_cmd.extend(["--limit", str(args.fill_limit)])
        if args.fill_model:
            fill_cmd.extend(["--model", args.fill_model])
        _run_cmd(fill_cmd, f"[4/6] {fill_script.name} 실행 (미번역 표제어 추가 보충)")
    else:
        print("\n[4/6] fill_ko_gloss.py 단계 생략 (--fill-ko 옵션 지정 시 실행)")

    # 5. Static DB 샤드 내보내기
    if not args.skip_export:
        export_script = _resolve_companion_script(
            script_dir, "export_lexicon.py", preferred_names=("3_export_lexicon.py", "4_export_lexicon.py")
        )
        export_cmd = [
            py,
            str(export_script),
            "-d",
            str(args.db),
            "-o",
            str(args.out),
            "-m",
            str(args.max_mb),
        ]
        _run_cmd(export_cmd, f"[5/6] {export_script.name} 실행 (data/*.json 및 manifest.json 갱신)")

    # 6. how.html 자동 갱신 (중간·수동태 연결 목록 + 출처별 문법 태그 통합 기준표)
    if not args.skip_how_update and args.how_html.exists():
        mp_log_file = args.db.with_name(f"{args.db.stem}_mediopassive_lsj_log.json")
        if mp_log_file.exists() or args.index_html.exists():
            print(f"\n[6/6] {args.how_html} 자동 갱신 중 (중간·수동태 목록 + 문법 태그 기준표)...")
            update_how_html(
                log_path=mp_log_file,
                how_path=args.how_html,
                index_html_path=args.index_html,
            )

    # 최종 검증
    if args.verify:
        verify_sample_words(args.db, args.out, args.verify)

    print("\n전체 파이프라인 작업이 정상적으로 완료되었습니다.")


if __name__ == "__main__":
    main()

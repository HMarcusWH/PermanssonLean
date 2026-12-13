"""Literal, separately namespaced manuscript inventories; no novelty adjudication.

This module preserves the complete historical evidence objects.  It deliberately
does not infer full theorem types, scholarly priority, independent acceptance, or
semantic equivalence from a filename, a source citation, or a successful parser.
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import zipfile

ROOT = Path(__file__).resolve().parents[2]
ANCHOR = "5d15113348be61000e2bf764a3eaf1fd88c10099"
NOVELTY = Path("research/novelty")
PAPER = Path("paper2/v2.0.1")
ARCHIVE = PAPER / "Permansson_Regimes_v2_0_1_Source_and_Concordance_2026-11-20.zip"
GUIDE = Path("docs/reference/Permansson_Mathematical_Reference_Guide_v1.1.1.md")
GUIDE_MANIFEST = Path("docs/reference/MODULE_MANIFEST_v1.1.1.json")
CASE_DOSSIER = Path("research/post_v201/unified_integration/case_evidence_crosswalk.v2.json")
PREFIX = "Permansson_Regimes_v2_0_1/"
KIND_COUNTS = {"theorem": 51, "proposition": 40, "lemma": 16, "corollary": 6,
               "definition": 15, "example": 17, "counterexample": 1, "construction": 1}
CLASSES = {"ESTABLISHED_SUBSTRATE_COMPARISON", "FORMALIZATION_OR_SPECIALIZATION_CANDIDATE",
           "FRAMEWORK_SYNTHESIS_CANDIDATE", "FRAMEWORK_SPECIFIC_RESULT_CANDIDATE",
           "COUNTEREXAMPLE_CANDIDATE", "UNRESOLVED_PRIOR_ART_REVIEW"}


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strict_json(data: bytes | str):
    def pairs(xs):
        out = {}
        for key, value in xs:
            if key in out:
                raise ValueError(f"duplicate JSON key: {key}")
            out[key] = value
        return out
    return json.loads(data, object_pairs_hook=pairs,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))


def canonical(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode()


def _historical(root: Path, path: Path) -> bytes:
    value = (root / path).read_bytes()
    old = subprocess.run(["git", "show", f"{ANCHOR}:{path.as_posix()}"], cwd=root,
                         check=True, capture_output=True).stdout
    if value != old:
        raise ValueError(f"historical bytes changed: {path}")
    return value


def historical_pins(root: Path = ROOT) -> list[dict]:
    paths = [ARCHIVE, GUIDE, GUIDE_MANIFEST, PAPER / "indices/statement_index.json",
             PAPER / "indices/source_citation_index.json",
             PAPER / "indices/earlier_paper_written_obligations.json",
             PAPER / "PUBLICATION_MANIFEST.json",
             PAPER / "Permansson_Regimes_v2_0_1_Reviewed_Manuscript_2026-11-20.pdf",
             Path("docs/reference/Permansson_Mathematical_Reference_Guide_v1.1.1.pdf")]
    return [{"path": p.as_posix(), "sha256": sha256(_historical(root, p)),
             "bytes": len((root / p).read_bytes()), "git_anchor": ANCHOR} for p in paths]


def archived_sources(root: Path = ROOT) -> dict[str, bytes]:
    _historical(root, ARCHIVE)
    out = {}
    with zipfile.ZipFile(root / ARCHIVE) as archive:
        seen = set()
        manifest = strict_json(archive.read(PREFIX + "MANIFEST.json"))
        hashes = {x["path"]: x["sha256"] for x in manifest["files"]}
        for item in archive.infolist():
            name = item.filename
            path = PurePosixPath(name)
            if (name in seen or not name.startswith(PREFIX) or path.is_absolute()
                    or any(x in ("", ".", "..") for x in path.parts)
                    or ((item.external_attr >> 16) & 0o170000) == 0o120000):
                raise ValueError("unsafe or duplicate archived member")
            seen.add(name)
            relative = name[len(PREFIX):]
            if name.endswith((".tex", ".bib")) or relative.startswith("computations/") or relative == "build_index.py":
                if item.file_size > 4_000_000:
                    raise ValueError("oversized archived source")
                data = archive.read(item)
                if sha256(data) != hashes.get(relative):
                    raise ValueError(f"archive manifest mismatch: {relative}")
                out[relative] = data
    if sum(name.endswith(".tex") for name in out) != 51:
        raise ValueError("complete historical TeX inventory changed")
    return out


def _environment(source: str, kind: str, label: str) -> tuple[str, str, int]:
    pattern = re.compile(r"\\begin\{" + re.escape(kind) + r"\}(?:\[[^\]]*\])?" +
                         r"(?:(?!\\end\{" + re.escape(kind) + r"\}).)*" +
                         r"\\end\{" + re.escape(kind) + r"\}", re.S)
    hits = [m for m in pattern.finditer(source) if f"\\label{{{label}}}" in m.group()]
    if len(hits) != 1:
        raise ValueError(f"statement environment not uniquely resolved: {label}")
    match = hits[0]
    # Context is literal, not a purported extraction of all mathematical premises.
    starts = [m.start() for m in re.finditer(r"\\(?:sub)?section\*?\{", source[:match.start()])]
    context_start = starts[-1] if starts else 0
    return match.group(), source[context_start:match.start()], source.count("\n", 0, match.start()) + 1


def paper_rows(root: Path = ROOT) -> list[dict]:
    sources = archived_sources(root)
    index = strict_json(_historical(root, PAPER / "indices/statement_index.json"))
    citations = strict_json(_historical(root, PAPER / "indices/source_citation_index.json"))
    rows = []
    for item in index:
        raw = sources[item["file"]]
        statement, context, line = _environment(raw.decode(), item["kind"], item["label"])
        rows.append({"id": "paper_v2_0_1/" + item["label"], "namespace": "paper_v2_0_1",
                     "kind": item["kind"], "title": item["title"], "literal_label": item["label"],
                     "source": {"archive": ARCHIVE.as_posix(), "member": PREFIX + item["file"],
                                "sha256": sha256(raw), "line": line},
                     "literal_statement_tex": statement, "literal_local_context_tex": context,
                     "scope": "Read the complete pinned source file and its referenced definitions; local context is not an exhaustive premise extraction.",
                     "printed_source_routes": [x for x in citations if x["file"] == item["file"] and
                                               x["nearest_preceding_label"] == item["label"]],
                     "source_route_semantic_equivalence_certified": False,
                     "independent_scholarly_review": None, "novelty_accepted": False})
    counts = {kind: sum(x["kind"] == kind for x in rows) for kind in KIND_COUNTS}
    if len(rows) != 147 or counts != KIND_COUNTS or len({x["id"] for x in rows}) != 147:
        raise ValueError("147-item inventory or literal kinds changed")
    return rows


def core_rows(root: Path = ROOT) -> list[dict]:
    text = _historical(root, GUIDE).decode()
    section = text.split("# Paper-to-Lean interpretations — all 24 formal-core obligations\n", 1)[1]
    section = section.split("# Important paper-to-Lean witness distinction", 1)[0]
    matches = list(re.finditer(r"^## (\d{2})\. (.+)$", section, re.M))
    rows = []
    for i, match in enumerate(matches):
        literal = section[match.start():matches[i + 1].start() if i + 1 < len(matches) else len(section)].rstrip()
        title = match.group(2)
        kind = {"Thm.": "theorem", "Prop.": "proposition", "Cor.": "corollary", "Def.": "definition"}[title.split()[0]]
        def part(name):
            value = literal.split(f"**{name}:** ", 1)[1]
            return value.split("\n\n", 1)[0]
        rows.append({"id": "core_interpretation_v1_1_1/" + match.group(1),
                     "namespace": "core_interpretation_v1_1_1", "kind": kind, "title": title,
                     "literal_interpretation_markdown": literal,
                     "literal_prerequisites_and_quantifiers": part("Formal prerequisites and quantifiers"),
                     "literal_conclusion_interpretation": part("Interpretation"),
                     "source": {"path": GUIDE.as_posix(), "sha256": sha256(text.encode()),
                                "section_sha256": sha256(literal.encode())},
                     "historical_scope_verdict": re.search(r"\*\*Verdict:\*\* `([^`]+)`", literal).group(1),
                     "status": "PRESERVED_HISTORICAL_INTERPRETATION_NOT_NEW_REVIEW",
                     "independent_scholarly_review": None, "novelty_accepted": False})
    if [x["id"].split("/")[1] for x in rows] != [f"{i:02}" for i in range(1, 25)]:
        raise ValueError("complete ordered 24-core inventory required")
    return rows


def candidate_paper_rows(root: Path = ROOT) -> list[dict]:
    """Keep new written statements separate from both old147 and Lean openings."""
    base = Path('paper2/next-edition-candidate')
    kinds = 'theorem|proposition|lemma|corollary|claim|definition|assumption|construction|algorithm|example|counterexample|problem|openproblem'
    rows = []
    for chapter in range(32,38):
        path = base / f'sections/C{chapter}.tex'
        raw = (root/path).read_bytes(); text = raw.decode()
        for match in re.finditer(r'\\begin\{('+kinds+r')\}(?:\[([^\]]*)\])?',text):
            end = text.find('\\end{'+match[1]+'}',match.end())
            if end < 0: raise ValueError('unterminated candidate statement')
            label = re.search(r'\\label\{([^}]+)\}',text[match.start():end])
            if label is None: raise ValueError('unlabelled candidate statement')
            literal,context,line = _environment(text,match[1],label[1])
            rows.append({'id':'paper_candidate/'+label[1], 'namespace':'paper_candidate',
                         'kind':match[1], 'title':match[2] or match[1].capitalize(),
                         'literal_label':label[1],
                         'source':{'path':path.as_posix(),'sha256':sha256(raw),'line':line},
                         'literal_statement_tex':literal,'literal_local_context_tex':context,
                         'status':'WRITTEN_CANDIDATE_KERNEL_AND_SEMANTIC_REVIEW_SEPARATE',
                         'scope':'Read the whole chapter and exact referenced source contracts; a written proof is not an authenticated compiler record or a scholarly priority decision.',
                         'source_route_semantic_equivalence_certified':False,
                         'independent_scholarly_review':None,'novelty_accepted':False})
    if len({r['id'] for r in rows})!=len(rows):
        raise ValueError('duplicate candidate manuscript label')
    return rows


def case_rows(root: Path = ROOT) -> list[dict]:
    docket = strict_json((root / CASE_DOSSIER).read_bytes())
    guide = strict_json(_historical(root, GUIDE_MANIFEST))["certification_cases"]
    original = {x["key"]: x for x in guide}
    rows = []
    for case in docket["cases"]:
        if case["case_key"] not in original or original[case["case_key"]]["status"] != case["frozen_status"]:
            raise ValueError("case namespace or historical status changed")
        rows.append({"id": "case_claim/" + case["case_key"], "namespace": "case_claim",
                     "kind": "certification_case", "title": case["criterion"].get("purpose", case["case_id"]),
                     "case_key": case["case_key"], "frozen_status": case["frozen_status"],
                     "literal_criterion": copy.deepcopy(case["criterion"]),
                     "literal_criterion_sha256": case["criterion_sha256"],
                     "literal_historical_scope": case["frozen_limitation"],
                     "full_declaration_requirements": copy.deepcopy(case["historical_required_declarations"]),
                     "source": {"path": CASE_DOSSIER.as_posix(), "case_key": case["case_key"]},
                     "independent_case_accepted": False,
                     "independent_scholarly_review": None, "novelty_accepted": False})
    if len(rows) != 56 or set(original) != {x["case_key"] for x in rows}:
        raise ValueError("complete separately namespaced 56-case inventory required")
    return rows


def new_source_paths(root: Path = ROOT) -> list[str]:
    """All added/changed source files, including new declarations in old files.

    Every declaration in a changed file is indexed; that does not make every
    declaration new. This conservative inventory avoids losing additions inside
    an existing module merely because its path was present at the anchor.
    """
    entries = subprocess.run(["git", "ls-tree", "-r", ANCHOR], cwd=root,
                             check=True, capture_output=True, text=True).stdout.splitlines()
    baseline = {line.split('\t',1)[1]:line.split('\t',1)[0].split()[2] for line in entries}
    selected = []
    for top in ("PermanssonLean", "PermanssonResearch"):
        for path in (root/top).rglob('*.lean'):
            name=path.relative_to(root).as_posix();raw=path.read_bytes()
            blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
            if baseline.get(name)!=blob: selected.append(name)
    return sorted(selected)


def new_rows(root: Path = ROOT) -> list[dict]:
    rows = []
    for path in new_source_paths(root):
        text = (root / path).read_text()
        frames = []
        # A lexical source inventory is explicitly weaker than kernel elaboration.
        for i, line in enumerate(text.splitlines(), 1):
            nm = re.match(r"^namespace\s+([A-Za-z0-9_.'»«]+)\s*$", line)
            if nm:
                frames.append(("namespace", nm.group(1)))
            elif re.match(r"^(?:noncomputable\s+)?section(?:\s+[A-Za-z0-9_.'»«]+)?\s*$", line):
                frames.append(("section", ""))
            elif re.match(r"^end(?:\s+[A-Za-z0-9_.'»«]+)?\s*$", line) and frames:
                frames.pop()
            m = re.match(r"^(?:@\[[^]]+\]\s*)*(?:(?:noncomputable|protected|private)\s+)*(theorem|lemma|def|structure|abbrev|class)\s+([A-Za-z0-9_.'»«]+)", line)
            if m:
                name = ".".join([name for kind, name in frames if kind == "namespace"] + [m.group(2)])
                rows.append({"id": "candidate_source/" + path + "#" + name,
                             "namespace": "candidate_source", "kind": m.group(1), "title": name,
                             "source": {"path": path, "sha256": sha256(text.encode()), "line": i},
                             "literal_declaration_opening": line,
                             "complete_source_is_authoritative": True,
                             "inventory_scope":"DECLARATION_IN_ADDED_OR_CHANGED_FILE_NOT_ASSERTED_NEW_THEOREM",
                             "full_elaborated_type": None, "transitive_axiom_receipt": None,
                             "status": "SOURCE_INDEXED_KERNEL_AND_SEMANTIC_QUALIFICATION_SEPARATE",
                             "independent_scholarly_review": None, "novelty_accepted": False})
    if len({x["id"] for x in rows}) != len(rows):
        raise ValueError("duplicate lexical candidate declaration")
    return rows


def historical_reconciliations(root: Path = ROOT) -> list[dict]:
    old = strict_json(_historical(root, PAPER / "indices/earlier_paper_written_obligations.json"))
    reasons = {
        "PRIOR-012": "The recovered v0.1.0 occurrence is indexed historically; no exhaustive clause-by-clause comparison of that complete edition to v2.0.1 and this candidate has been executed or independently reviewed.",
        "PRIOR-013": "A v0.1.3 source is available in the user's project sources, but the repository inventory is not a complete old/new assumption, example and exclusion diff; those clauses remain an explicit comparison task.",
        "PRIOR-014": "A v0.1.6 source is available in the user's project sources; matching current example families does not resolve every earlier feedback, identification and generalization clause.",
        "PRIOR-015": "The v0.1.7 source and proofreading bundle have separate provenance. No exhaustive v0.1.7-to-v0.1.8 correction ledger has been authenticated against every test claim and prose clause.",
        "PRIOR-040": "The historical source-wording clarification is retained: completion intervals are not an independently established general distance theorem.",
        "PRIOR-050": "The complete v1.1.1 guide is preserved literally here. That does not reconcile the unique content of every A-F draft and v0.9/v0.9.1/v0.9.2/v1.0/v1.1 edition or constitute independent semantic review of every historical change."}
    out = []
    for obligation in old["obligations"]:
        for item in obligation["requirement_treatments"]:
            if item["written_treatment_status"] == "substantive_written_treatment":
                continue
            key = obligation["obligation_id"]
            out.append({"id": f"{key}/requirement_{item['requirement_number']}",
                        "source_family": obligation["source_family"],
                        "source_content_ids": obligation["source_content_ids"],
                        "literal_historical_requirement": copy.deepcopy(item),
                        "status": "PRESERVED_WORDING_CLARIFICATION" if key == "PRIOR-040" else "OPEN_SPECIFIC_HISTORICAL_RECONCILIATION",
                        "current_reason": reasons[key],
                        "closure_criterion": "Pin complete earlier bytes; enumerate each changed clause; map preservation/correction to literal candidate text and source; retain an independently attributable semantic review.",
                        "independent_reconciliation_complete": False})
    if len(out) != 9 or sum(x["status"].startswith("OPEN") for x in out) != 8:
        raise ValueError("five historical deltas plus three guide gaps must remain visible")
    return out


def build_catalog(root: Path = ROOT) -> dict:
    rows = paper_rows(root) + core_rows(root) + case_rows(root) + candidate_paper_rows(root) + new_rows(root)
    return {"format": "Permansson.Novelty.StatementCatalog.v2",
            "status": "COMPLETE_LITERAL_INVENTORIES_SCHOLARLY_REVIEW_PENDING",
            "historical_anchor": ANCHOR, "historical_pins": historical_pins(root),
            "inventory_counts": {"paper_v2_0_1": 147, "core_interpretation_v1_1_1": 24,
                                 "case_claim": 56,
                                 "paper_candidate":sum(r['namespace']=='paper_candidate' for r in rows),
                                 "candidate_source":sum(r['namespace']=='candidate_source' for r in rows)},
            "paper_kind_counts": KIND_COUNTS, "rows": rows,
            "historical_reconciliations": historical_reconciliations(root),
            "priority_or_originality_accepted": False, "publication_approved": False,
            "independent_scholarly_review": None,
            "scope": "Literal coverage, kinds, full statement environments, local contexts and source routes. Neither counts nor source compilation establish scholarly novelty or independent case acceptance."}


def validate_catalog(value: dict, root: Path = ROOT) -> None:
    if value != build_catalog(root):
        raise ValueError("catalog differs from complete literal source reconstruction")


def validate_crosswalk(value: dict, catalog: dict, literature: dict) -> None:
    expected = {x["id"]: x for x in catalog["rows"]}
    refs = {x["id"]: x for x in literature["sources"]}
    if value.get("format") != "Permansson.Novelty.TheoremCrosswalk.v2":
        raise ValueError("wrong crosswalk format")
    if value.get("catalog_sha256") != sha256(canonical(catalog)):
        raise ValueError("crosswalk catalog binding mismatch")
    if value.get("literature_sha256") != sha256(canonical(literature)):
        raise ValueError("literature identity changed; comparison revalidation required")
    if value.get("comparisons") != TARGETED_COMPARISONS:
        raise ValueError("primary comparison content changed")
    if value.get("priority_accepted") is not False or value.get("independent_scholarly_review") is not None:
        raise ValueError("unreviewed crosswalk promotion")
    rows = value.get("rows", [])
    if len(rows) != len(expected) or {x.get("statement_id") for x in rows} != set(expected):
        raise ValueError("crosswalk omissions, duplicates or namespace collisions")
    for row in rows:
        statement = expected[row["statement_id"]]
        selected = TARGETED_ITEMS.get(row["statement_id"])
        wanted_class = selected[1] if selected else "UNRESOLVED_PRIOR_ART_REVIEW"
        wanted_id = selected[0] if selected else None
        if row.get("classification") != wanted_class or row.get("comparison_id") != wanted_id:
            raise ValueError("known substrate or unresolved statement relabelled without review")
        wanted_sources = TARGETED_COMPARISONS[wanted_id]["sources"] if wanted_id else []
        if row.get("comparison_source_ids") != wanted_sources:
            raise ValueError("wrong comparison source set")
        if row.get("literal_kind") != statement["kind"] or row.get("classification") not in CLASSES:
            raise ValueError("literal kind or classification mismatch")
        if row.get("priority_accepted") is not False or row.get("independent_review") is not None:
            raise ValueError("unreviewed priority promotion")
        if row.get("literal_statement_sha256") != sha256(canonical(statement)):
            raise ValueError("literal assumptions/conclusion record changed")
        for key in row.get("comparison_source_ids", []):
            if key not in refs:
                raise ValueError("unknown literature source")
        if row.get("comparison_status") == "TARGETED_PRIMARY_TEXT_COMPARISON":
            ids = row.get("comparison_source_ids", [])
            if not ids or not all(refs[key].get("review_status") == "FULL_TEXT_TARGETED_SECTIONS_READ" for key in ids):
                raise ValueError("bibliographic discovery promoted to full-text comparison")
        elif row.get("comparison_status") != "OPEN_STATEMENT_SPECIFIC_COMPARISON":
            raise ValueError("unknown comparison status")
        if not isinstance(row.get("boundary"), str) or not row["boundary"].strip():
            raise ValueError("missing statement-specific scope boundary")
    # Bind the reported totals and scope prose to the same literal rows the
    # generator selected. JSON encoding distinguishes integers from floats.
    if canonical(value) != canonical(_derive_crosswalk(catalog, literature)):
        raise ValueError("crosswalk differs from complete comparison reconstruction")


def write_catalog(root: Path = ROOT) -> dict:
    value = build_catalog(root)
    destination = root / NOVELTY / "statement_catalog.v2.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")
    return value


# These comparisons summarize inspected primary passages. They are scoped
# relations, not declarations of priority, semantic equivalence, or acceptance.
TARGETED_COMPARISONS = {
    "intervention_transport": {
        "sources": ["L09", "L10"],
        "primary_passages": ["L09 Definition 3, Lemma 5 and Theorem 6", "L10 Definitions 3.5, 3.7, 3.13 and 3.15; Theorems 3.8 and 3.9"],
        "shared_structure": "Intervention-indexed distributions must commute with a representation map; observational equality alone is insufficient.",
        "premise_difference": "Permansson's cited propositions require canonical path-law intertwining for baseline and matched interventions, transported properties, comparison domains and regime/grounding gates. The reviewed SCM texts specify exact or uniform causal-model transformations and constrained intervention maps. The model categories and quantified laws differ.",
        "conclusion_boundary": "The shared preservation principle is established prior structure. No theorem-equivalence, originality, or priority verdict follows from this targeted comparison.",
    },
    "belief_control": {
        "sources": ["L11", "L12"],
        "primary_passages": ["L11 Section 3, Theorems 3.1, 3.6 and 3.7", "L12 Sections 3--6, Theorems 6.1 and 6.2"],
        "shared_structure": "The belief state is a conditional law and reduces a partially observed problem to a completely observed one under explicit kernel and cost assumptions.",
        "premise_difference": "Chapter 18 uses finite transition and observation distributions with real weights. The application receipts check rational input rows, chronological history laws and complete feasible policy trees. The primary papers treat Borel models and weak or semi-uniform Feller conditions with compactness and cost hypotheses for optimality. Their broader statements do not discharge the receiver's literal-data or hidden-monitor obligations.",
        "conclusion_boundary": "Belief reduction and optimal-policy existence are established substrate. The exact finite alpha-envelope's complete comparison with its classical source remains open; no new general measurable-selection theorem is inferred.",
    },
    "assurance_contracts": {
        "sources": ["L13"],
        "primary_passages": ["L13 Section 2.1, assumption/guarantee interpretation (2.1)"],
        "shared_structure": "A guarantee is conditional on its associated environment assumptions; component composition must make those assumptions explicit.",
        "premise_difference": "The numerical receipt definition additionally binds literal request data, independent arithmetic equations and optional receiving proof execution. The system-design contract passage supplies an architectural comparison, not a proof of the particular parser, certificate checker or cryptographic binding.",
        "conclusion_boundary": "Classified as a framework synthesis candidate; the inherited assume/guarantee principle is not claimed as novel.",
    },
}
TARGETED_ITEMS = {
    "paper_v2_0_1/thm:C05-representation": ("intervention_transport", "FORMALIZATION_OR_SPECIALIZATION_CANDIDATE"),
    "paper_v2_0_1/thm:C16:exact": ("intervention_transport", "FORMALIZATION_OR_SPECIALIZATION_CANDIDATE"),
    "core_interpretation_v1_1_1/20": ("intervention_transport", "FORMALIZATION_OR_SPECIALIZATION_CANDIDATE"),
    "core_interpretation_v1_1_1/21": ("intervention_transport", "FORMALIZATION_OR_SPECIALIZATION_CANDIDATE"),
    "core_interpretation_v1_1_1/22": ("intervention_transport", "FORMALIZATION_OR_SPECIALIZATION_CANDIDATE"),
    "paper_v2_0_1/prop:C18-filter": ("belief_control", "FORMALIZATION_OR_SPECIALIZATION_CANDIDATE"),
    "paper_v2_0_1/thm:C18-alpha": ("belief_control", "FORMALIZATION_OR_SPECIALIZATION_CANDIDATE"),
    "paper_v2_0_1/def:receipt-contract": ("assurance_contracts", "FRAMEWORK_SYNTHESIS_CANDIDATE"),
    "paper_v2_0_1/prop:reflection-chain": ("assurance_contracts", "FRAMEWORK_SYNTHESIS_CANDIDATE"),
}


def _derive_crosswalk(catalog: dict, literature: dict) -> dict:
    rows = []
    for statement in catalog["rows"]:
        sid, kind = statement["id"], statement["kind"]
        chosen = TARGETED_ITEMS.get(sid)
        if chosen:
            comparison_id, classification = chosen
            comparison = TARGETED_COMPARISONS[comparison_id]
            source_ids = comparison["sources"]
            status = "TARGETED_PRIMARY_TEXT_COMPARISON"
            boundary = ("Targeted comparison for " + statement["title"] + ". " +
                        comparison["conclusion_boundary"])
        else:
            comparison_id, classification = None, "UNRESOLVED_PRIOR_ART_REVIEW"
            source_ids, status = [], "OPEN_STATEMENT_SPECIFIC_COMPARISON"
            if statement["namespace"] == "case_claim":
                boundary = ("This entry is the separate engineering criterion " + statement["case_key"] +
                            "; it is not counted as a theorem or novelty result. Its literal criterion, declarations, historical objections and independent review remain authoritative.")
            elif statement["namespace"] == "candidate_source":
                boundary = ("The source opening for " + statement["title"] +
                            " is inventoried with its full source digest. A lexical declaration does not supply an elaborated type, semantic-equivalence judgment or a completed primary-literature comparison.")
            else:
                boundary = ("The complete literal " + kind + " and its local context for " + statement["title"] +
                            " are preserved. A statement-specific primary-text premise/conclusion comparison has not yet been completed; title or source-name similarity is insufficient.")
        rows.append({"statement_id": sid, "literal_kind": kind,
                     "literal_statement_sha256": sha256(canonical(statement)),
                     "classification": classification, "comparison_id": comparison_id,
                     "comparison_source_ids": source_ids, "comparison_status": status,
                     "boundary": boundary, "priority_accepted": False, "independent_review": None})
    result = {"format": "Permansson.Novelty.TheoremCrosswalk.v2",
              "status": "COMPLETE_INVENTORY_TARGETED_COMPARISONS_WITH_EXPLICIT_OPEN_ROWS",
              "catalog_sha256": sha256(canonical(catalog)),
              "literature_sha256": sha256(canonical(literature)),
              "comparisons": copy.deepcopy(TARGETED_COMPARISONS), "rows": rows,
              "targeted_comparison_rows": sum(x["comparison_status"] == "TARGETED_PRIMARY_TEXT_COMPARISON" for x in rows),
              "open_comparison_rows": sum(x["comparison_status"] == "OPEN_STATEMENT_SPECIFIC_COMPARISON" for x in rows),
              "priority_accepted": False, "independent_scholarly_review": None}
    return result


def build_crosswalk(catalog: dict, literature: dict) -> dict:
    result = _derive_crosswalk(catalog, literature)
    validate_crosswalk(result, catalog, literature)
    return result


def write_crosswalk(root: Path = ROOT) -> dict:
    catalog = write_catalog(root)
    literature = strict_json((root / NOVELTY / "literature_register.v2.json").read_bytes())
    crosswalk = build_crosswalk(catalog, literature)
    (root / NOVELTY / "theorem_crosswalk.v2.json").write_text(json.dumps(crosswalk, ensure_ascii=False, indent=2) + "\n")
    return crosswalk


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write:
        result = write_crosswalk()
    else:
        catalog = strict_json((ROOT / NOVELTY / "statement_catalog.v2.json").read_bytes())
        validate_catalog(catalog)
        literature = strict_json((ROOT / NOVELTY / "literature_register.v2.json").read_bytes())
        result = strict_json((ROOT / NOVELTY / "theorem_crosswalk.v2.json").read_bytes())
        validate_crosswalk(result, catalog, literature)
    print(json.dumps({"status": result["status"], "rows": len(result["rows"]),
                      "targeted_comparison_rows": result["targeted_comparison_rows"],
                      "open_comparison_rows": result["open_comparison_rows"]}, sort_keys=True))

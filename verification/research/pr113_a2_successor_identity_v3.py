"""Current staged A2 identity under the native archive-policy transition.

Keep the historical staged and proposed active-30 readers byte-exact. Verify
the last staged source with its own reader, then check the current providers
against it. This source audit conveys no approval or compiler observation.
"""
from __future__ import annotations

from pathlib import Path

import localized_prefix_support as original
import pr113_a2_successor_identity as prior
from pr113_a2_successor_identity import demand

FORMAT = "Permansson.PR113.A2SuccessorIdentityCandidate.v3"
PREVIOUS = "80a093c892fbaca2f6f4e3fbd479c52ea95af561"
CONTRACT = "verification/integrity/workflow_contract.py"
TRANSITION = {
    CONTRACT: "f05984a45220ff762914f7cf7e55499207539936",
    ".github/workflows/application-release.yml": "7549c743f54f7a1c490745523d1b06c5fda0b27d",
    "verification/research/archive_successor_policy_v3.json": "12bb708af3a358645ab295c3ed62c2e00535083e",
}
PRESERVED = (
    "verification/research/archive_successor_policy_v1.json",
    "verification/research/archive_successor_policy_v2.json",
    "verification/research/pr113_a2_successor_identity.py",
    "verification/research/pr113_a2_successor_identity_v2.py",
)


def reconcile(old: dict, previous: dict, current: dict) -> dict:
    """Compare three genuine trees, without substituting a legacy blob in HEAD."""
    record = prior.reconcile(old, previous)
    demand(set(old) <= set(current), "historical provider deleted")
    # Keep every PR79 provider except the explicitly reviewed contract,
    # reviewable Markdown and the separately verified additive import root.
    docs = original.REVIEWABLE_DOCUMENTATION
    fixed = (set(old) - docs - {CONTRACT, "PermanssonResearch.lean"}
             | set(original.ACCEPTED_A2_PROOF_BLOBS) | set(prior.INHERITED_A2_VERIFIERS)
             | set(PRESERVED))
    for path in sorted(fixed):
        demand(path in previous and current.get(path) == previous[path],
               "staged A2 provider changed: " + path)
    for path, oid in TRANSITION.items():
        demand(current.get(path) == ("100644", oid), "native transition differs: " + path)
    modified = {path for path in old if current[path] != old[path]}
    demand(modified - docs - {"PermanssonResearch.lean"} == set(prior.PINNED_MODIFIED_PROVIDERS)
           and "PermanssonResearch.lean" in modified, "A2 provider inventory differs")
    for path in modified & docs:
        demand(old[path][0] == current[path][0] == "100644", "document mode changed: " + path)
    return {**record, "modified_old_provider_paths": sorted(modified),
            "reviewable_documentation_paths": sorted(modified & docs),
            "previous_staged_source": PREVIOUS, "native_transition_blobs": dict(TRANSITION)}


def audit(repo: Path, head: str) -> dict:
    repo = repo.resolve(strict=True)
    demand(prior.SHA.fullmatch(head) is not None, "invalid reviewed head")
    demand(Path(original.git_text(repo, "rev-parse", "--show-toplevel")).resolve() == repo,
           "not a genuine repository root")
    checked, current_tree = prior.check_checkout_identity(repo, head)
    demand(original.git_text(repo, "rev-parse", original.BASE + "^{tree}") == original.BASE_TREE,
           "historical PR79 source/tree identity changed")
    original.git_bytes(repo, "merge-base", "--is-ancestor", original.BASE, PREVIOUS)
    original.git_bytes(repo, "merge-base", "--is-ancestor", PREVIOUS, head)
    demand(not original.git_bytes(repo, "status", "--porcelain=v1", "--untracked-files=all"),
           "successor source has tracked or untracked modifications")

    def tree(revision):
        return original.parse_tree(original.git_bytes(repo, "ls-tree", "-r", "-z", revision))

    old, previous, current = tree(original.BASE), tree(PREVIOUS), tree(checked)
    delta = reconcile(old, previous, current)
    prior.verify_root(repo, old, current)
    for path, (mode, blob) in sorted(current.items()):
        actual = original.read_member(repo, path)
        demand(original.blob_sha(actual) == blob, "source file differs from exact Git blob: " + path)
        if path in original.REVIEWABLE_DOCUMENTATION:
            demand(b"\r" not in actual and actual.endswith(b"\n"),
                   "noncanonical reviewed documentation: " + path)
        if path in original.ACCEPTED_A2_PROOF_BLOBS:
            original.source_firewall(actual.decode("utf-8", "strict"))
        if path.endswith(".lean") and path.startswith("PermanssonResearch/"):
            demand(mode == "100644", "unexpected research proof mode: " + path)
    return {
        "format": FORMAT, "status": "SOURCE_IDENTITY_CANDIDATE_NEEDS_INDEPENDENT_SECURITY_REVIEW",
        "head_sha": head, "checked_sha": checked, "head_tree_sha": current_tree,
        "inherited_baseline": original.BASE, "inherited_baseline_tree": original.BASE_TREE,
        "successor_delta": delta, "current_file_count": len(current),
        "source_byte_identity_checked": True, "original_a2_compiler_run": False,
        "successor_a2_compiler_run": False, "historical_verifier_replaced": False,
        "independent_security_review": False, "mathematical_acceptance": False,
        "full_release_approved": False,
    }


def inspect_successor_repo(repo: Path) -> dict:
    checked = original.git_text(repo, "rev-parse", "HEAD")
    parents = original.git_text(repo, "show", "-s", "--format=%P", checked).split()
    head = parents[1] if len(parents) == 2 and parents[0] == prior.PR113_BASE else checked
    record = audit(repo, head)
    return {**record, "source_digest": record["head_tree_sha"], "git_head": record["checked_sha"],
            "git_head_tree": record["head_tree_sha"], "git_status": [], "files": {}}

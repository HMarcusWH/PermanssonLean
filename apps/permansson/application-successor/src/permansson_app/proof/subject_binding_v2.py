"""Exact receiver-owned subject and execution-attempt selection (I03).

A policy must come from the receiver, not from an untrusted artifact. The
selection digest binds the complete request, intended proposition, environment,
required premises, exact generated source bytes, negative control and context.
"""
from __future__ import annotations

from ..federation.provider_registry_v2 import validate_profile
from ..federation.typed_exchange_v2 import (antecedents, bounded, exact, hash_bytes, names,
                                            require, text)
from ..identity import canonical_bytes
from ..versioning import sha40, sha256 as digest

FORMAT = "Permansson.App.ReceiverProofPolicy.v2"
CONTEXT_FIELDS = ("event", "checked_commit", "checked_tree", "head_sha", "base_sha", "run_id", "job_id", "run_attempt")
SUBJECT_FILES = {"Request.json", "Subject.json", "Goal.txt", "Result.json"}
SOURCE_FILES = {"Instance.lean", "Mutation.lean", "Audit.lean"}
ENVIRONMENT_FILES = {"DependencyManifest.json", "Closure.json", "RuleRegistry.json", "ResourceProfile.json", "compiler.log"}
ENVIRONMENT_PINS = {"DependencyManifest.json": "dependency_manifest_sha256", "Closure.json": "closure_sha256",
                    "RuleRegistry.json": "rule_registry_sha256", "ResourceProfile.json": "resource_profile_sha256",
                    "compiler.log": "compiler_version_sha256"}
ARTIFACTS = frozenset(SUBJECT_FILES | SOURCE_FILES | ENVIRONMENT_FILES |
                      {"Type.json", "positive.log", "negative.log", "audit.log", "build.log"})


def positive_int(value):
    require(type(value) is int and 0 < value < 2**53, "expected positive exact execution integer")
    return value


def validate_context(context, source):
    exact(context, CONTEXT_FIELDS, "execution context")
    require(context["checked_commit"] == source["commit"] and context["checked_tree"] == source["tree"],
            "selected checkout does not match provider source")
    sha40(context["checked_commit"])
    sha40(context["checked_tree"])
    event = context["event"]
    if event == "local":
        require(all(context[k] is None for k in CONTEXT_FIELDS[3:]), "local context cannot claim hosted identities")
    elif event in ("push", "pull_request"):
        sha40(context["head_sha"])
        for k in ("run_id", "job_id", "run_attempt"):
            positive_int(context[k])
        if event == "push":
            require(context["base_sha"] is None and context["head_sha"] == context["checked_commit"],
                    "push context does not bind its checked head")
        else:
            sha40(context["base_sha"])
            require(len({context["base_sha"], context["head_sha"], context["checked_commit"]}) == 3,
                    "PR context requires distinct base/head/checked commit")
    else:
        require(False, "unsupported execution event")
    # Actual Git parents and hosted run authenticity are later separate gates.
    return context


def validate_policy(policy):
    bounded(policy)
    exact(policy, ("format", "profile", "context", "expected_files", "expected_lean", "used_antecedents", "negative"),
          "receiver proof policy")
    require(policy["format"] == FORMAT, "unsupported proof selection")
    profile = validate_profile(policy["profile"])
    validate_context(policy["context"], profile["source"])
    pins = exact(policy["expected_files"], SUBJECT_FILES | SOURCE_FILES, "selected literal bytes")
    for value in pins.values():
        digest(value)
    lean = exact(policy["expected_lean"], ("declaration", "type_sha256", "universes"), "selected proposition")
    text(lean["declaration"], max_length=512)
    digest(lean["type_sha256"])
    names(lean["universes"])
    antecedents(policy["used_antecedents"])
    neg = exact(policy["negative"], ("line", "term", "actual_type_sha256", "expected_type"), "negative control")
    positive_int(neg["line"])
    text(neg["term"], max_length=512)
    require(neg["term"] == lean["declaration"].rsplit(".", 1)[-1] or neg["term"] == lean["declaration"],
            "negative control must target selected declaration")
    digest(neg["actual_type_sha256"])
    require(neg["expected_type"] == "False", "v2 supports only the selected false-conclusion mutation")
    return policy


def selection_digest(policy):
    validate_policy(policy)
    return hash_bytes(canonical_bytes({"domain": FORMAT, "selection": policy}))


def expected_scope(policy):
    p = validate_policy(policy)["profile"]
    return dict(provider=p["provider"], repository=p["source"]["repository"], capability=p["capability"],
                subject_sha256=selection_digest(policy), source_commit=p["source"]["commit"], source_tree=p["source"]["tree"])

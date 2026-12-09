"""Receiver-selected proof profiles. A registry is not an execution admission.

The caller supplies an independently trusted registry. The producer may only
name an existing tuple. There is deliberately no built-in enabled provider or
mutable 'latest' selection, and no new key store.
"""
from __future__ import annotations

from .typed_exchange_v2 import (FFBBP, RECEIVER, LEAN_MODES, STANDARD_AXIOMS,
                                bounded, exact, names, require, source_pin, text)
from ..identity import canonical_bytes
from ..versioning import sha256 as digest
import re

FORMAT = "Permansson.App.ReceiverProviderRegistry.v2"
ENVIRONMENT_FIELDS = frozenset(("toolchain", "compiler_executable_sha256", "compiler_version_sha256",
    "dependency_manifest_sha256", "closure_sha256", "rule_registry_sha256", "resource_profile_sha256"))
TOOLCHAINS = {
    RECEIVER: "leanprover/lean4:v4.34.0",
    FFBBP: "leanprover/lean4:v4.35.0",
    "HMarcusWH/zeta-23-lean": "leanprover/lean4:v4.33.0-rc2",
    "HMarcusWH/Riemann-Encabulator-2": "leanprover/lean4:v4.33.0-rc2",
}


def identifier(value):
    require(type(value) is str and re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]{0,119}", value),
            "invalid provider/capability identity")
    return value


def validate_profile(profile):
    bounded(profile)
    exact(profile, ("provider", "capability", "mode", "origin", "source", "environment", "allowed_axioms"), "receiver profile")
    identifier(profile["provider"])
    identifier(profile["capability"])
    require(type(profile["mode"]) is str and profile["mode"] in LEAN_MODES,
            "only explicitly selected Lean transcript profiles are supported")
    require(profile["origin"] in ("local_observed", "signed_detached"), "unsupported observation boundary")
    source = source_pin(profile["source"])
    env = exact(profile["environment"], ENVIRONMENT_FIELDS, "build environment")
    require(source["repository"] in TOOLCHAINS and env["toolchain"] == TOOLCHAINS[source["repository"]],
            "source toolchain differs from the selected proof family")
    for key in ENVIRONMENT_FIELDS - {"toolchain"}:
        digest(env[key])
    allowed = names(profile["allowed_axioms"])
    require(set(allowed) <= STANDARD_AXIOMS, "unsupported receiver axiom policy")
    if source["repository"] == FFBBP:
        require(not allowed, "FFBBP strict empty-axiom policy")
    if profile["mode"] == "receiving_lean":
        require(source["repository"] == RECEIVER, "foreign proof cannot be a receiving proof")
    return profile


def select(registry, *, provider, capability, mode):
    """Resolve one exact receiver-owned profile. No implicit fallback."""
    bounded(registry)
    exact(registry, ("format", "profiles"), "receiver registry")
    require(registry["format"] == FORMAT and type(registry["profiles"]) is list and
            0 < len(registry["profiles"]) <= 128, "invalid registry")
    result = {}
    for profile in registry["profiles"]:
        validate_profile(profile)
        key = (profile["provider"], profile["capability"], profile["mode"])
        require(key not in result, "duplicate receiver profile")
        result[key] = profile
    identifier(provider)
    identifier(capability)
    require(type(mode) is str and (provider, capability, mode) in result, "profile is not selected")
    # Return an independent JSON copy, not a mutable registry alias.
    import json
    return json.loads(canonical_bytes(result[provider, capability, mode]))

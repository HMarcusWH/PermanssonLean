"""Staged, closed R1/R2 registry. Source pins are references, not origin authentication."""
from copy import deepcopy

FORMAT = "Permansson.Research.FiniteProviderRegistry.v1"
BASE_COMMIT = "70569629d99427e3dab4c7d737dbb02d37603e0d"
BASE_TREE = "029b188e58ce97da23fee3441f6b08136f75cf3b"
GRAPH = (
    ("k0", "kernel", ()),
    ("k1", "kernel", ()),
    ("a0", "kernel", ()),
    ("a1", "kernel", ()),
    ("survival", "survival", ("k0", "k1")),
    ("cq1", "cq1", ("k0", "k1", "survival")),
    ("transport", "transport", ("k0", "k1", "a0", "a1", "cq1")),
)
_PROVIDERS = {
    "kernel": {
        "capability": "finite.alpha_P_U.induced_kernel.numeric.v1",
        "producer": {
            "path": "apps/permansson/application-successor/src/permansson_app/receipts/finite_world.py",
            "git_blob": "550c26641726b45b976f3de7b7886e10b06b8060"
        },
        "checker": {
            "path": "apps/permansson/application-successor/src/permansson_app/receipts/finite_world.py",
            "git_blob": "550c26641726b45b976f3de7b7886e10b06b8060"
        },
        "lean_providers": [
            {
                "path": "PermanssonResearch/ApplicationBridge/FiniteWorldInput.lean",
                "git_blob": "9b2dc4b7a55d5f31867bf8a79ec0cb499c02d5dd"
            },
            {
                "path": "PermanssonResearch/ApplicationBridge/ControlTableReceipt.lean",
                "git_blob": "c7e639599bc0bf8c629167b19934d33faf05ab88"
            }
        ]
    },
    "survival": {
        "capability": "finite.killed_kernel.survival.numeric.v1",
        "producer": {
            "path": "apps/permansson/application-successor/src/permansson_app/engines/finite_survival.py",
            "git_blob": "a2ee8f3d0f48bf7a103f278aa06d8c03c2d1d160"
        },
        "checker": {
            "path": "apps/permansson/application-successor/src/permansson_app/receipts/finite_survival.py",
            "git_blob": "c3cad655eb488c17d1ba22cf691ea93766005700"
        },
        "lean_providers": [
            {
                "path": "PermanssonResearch/ApplicationBridge/MenuReceipt.lean",
                "git_blob": "b0e28d1c6f131c29b0fd1b281268ce2363c1f305"
            },
            {
                "path": "PermanssonResearch/ApplicationBridge/FiniteScoreReceipt.lean",
                "git_blob": "8913156660aa15ae1795e29d916e661ecac15b2b"
            }
        ]
    },
    "cq1": {
        "capability": "finite.cq1_constitutive_certificate.numeric.v1",
        "producer": {
            "path": "apps/permansson/application-successor/src/permansson_app/engines/cq1.py",
            "git_blob": "1c41a68635905258bc977dea22c31efc2b23d8a9"
        },
        "checker": {
            "path": "apps/permansson/application-successor/src/permansson_app/receipts/cq1.py",
            "git_blob": "e8e1dc72f1c235e56a2bcf6b5205fba29c8bf2f3"
        },
        "lean_providers": [
            {
                "path": "PermanssonResearch/ApplicationBridge/FiniteScoreReceipt.lean",
                "git_blob": "8913156660aa15ae1795e29d916e661ecac15b2b"
            }
        ]
    },
    "transport": {
        "capability": "finite.cq1_certificate_transport.numeric.v1",
        "producer": {
            "path": "apps/permansson/application-successor/src/permansson_app/engines/cq1_transport.py",
            "git_blob": "a943278dc8bb93f8f06c449c984031ba7ead0372"
        },
        "checker": {
            "path": "apps/permansson/application-successor/src/permansson_app/receipts/cq1_transport.py",
            "git_blob": "a93a8e37c3e5a2c8495861a375c84120e939694f"
        },
        "lean_providers": [
            {
                "path": "PermanssonResearch/ApplicationBridge/CQ1TransportReceipt.lean",
                "git_blob": "6021486ba310c899b81b7ebe50fad818c4dafd66"
            }
        ]
    }
}

def provider(kind):
    return deepcopy(_PROVIDERS[kind])

def reference():
    return {"repository":"HMarcusWH/PermanssonLean", "commit":BASE_COMMIT,
            "tree":BASE_TREE, "registry":FORMAT,
            "identity_status":"REFERENCE_ONLY_NOT_AUTHENTICATED"}

def wire_registry():
    return {"format":FORMAT, "active":False,
            "scope":"STAGED_NEUTRAL_FINITE_ARITHMETIC",
            "graph":[{"id":n,"kind":k,"parents":list(p)} for n,k,p in GRAPH],
            "providers":deepcopy(_PROVIDERS),
            "deferred":["R3","R4","R5","R6","R7","OS_BUDGET","A09"]}

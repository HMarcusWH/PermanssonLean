"""Run the pinned source SDK in an isolated interpreter and return its verified native bytes."""

import sys
from pathlib import Path


def main():
    source, binary, operation, registry, digest, proof, goal, policy = sys.argv[1:]
    sys.path.insert(0, source)
    from encabulator_proof import ProofVerifier

    client = ProofVerifier(
        binary,
        expected_registry_sha256=registry,
        expected_verifier_source_sha256=digest,
        timeout_seconds=10,
    )
    evidence, target, limits = (Path(p).read_bytes() for p in (proof, goal, policy))
    if operation == "conditional":
        result = client.verify_conditional(evidence, sequent=target, policy=limits)
    elif operation == "closed":
        result = client.verify(evidence, goal=target, policy=limits)
    else:
        raise ValueError("unknown verifier operation")
    if result.receipt is None:
        sys.stderr.write(result.status.value)
        return 1
    sys.stdout.buffer.write(result.receipt.canonical_bytes)
    return 0


if __name__ == "__main__":
    sys.exit(main())

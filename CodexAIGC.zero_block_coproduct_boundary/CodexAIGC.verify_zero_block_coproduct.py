"""Exact checks for coproduct decomposability in the zero-product (1,1,2) block.

The mathematical theorem is proved in the companion document.  This script
checks the finite-field consequences, the contraction-rank obstruction, and
the frozen F_2 enumeration dependency without importing its implementation.
It uses only the Python standard library.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path
from typing import Iterable, Sequence


HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "CodexAIGC.zero_block_coproduct_certificate.json"
MANIFEST = HERE / "CodexAIGC.manifest.json"
F2_FACTORS = (
    HERE.parent
    / "CodexAIGC.coproduct_structure"
    / "CodexAIGC.f2_coproduct_factorizations.json"
)


Tensor = tuple[int, int, int, int, int, int, int, int]
Matrix = tuple[tuple[int, int], tuple[int, int]]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_json(value: object) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")


def gl2(q: int) -> list[Matrix]:
    result: list[Matrix] = []
    for a, b, c, d in itertools.product(range(q), repeat=4):
        if (a * d - b * c) % q:
            result.append(((a, b), (c, d)))
    return result


def tensor_cube(v: tuple[int, int], q: int) -> Tensor:
    return tuple(
        v[i] * v[j] * v[k] % q
        for i, j, k in itertools.product(range(2), repeat=3)
    )  # type: ignore[return-value]


def scalar_multiple(c: int, t: Sequence[int], q: int) -> Tensor:
    return tuple(c * x % q for x in t)  # type: ignore[return-value]


def pure_cubes(q: int) -> set[Tensor]:
    result = {(0,) * 8}
    for v in itertools.product(range(q), repeat=2):
        if v == (0, 0):
            continue
        cube = tensor_cube(v, q)
        for c in range(1, q):
            result.add(scalar_multiple(c, cube, q))
    return result


def transform_tensor(t: Sequence[int], g: Matrix, scale: int, q: int) -> Tensor:
    output: list[int] = []
    for a, b, c in itertools.product(range(2), repeat=3):
        value = 0
        for i, j, k in itertools.product(range(2), repeat=3):
            value += (
                g[a][i]
                * g[b][j]
                * g[c][k]
                * t[4 * i + 2 * j + k]
            )
        output.append(scale * value % q)
    return tuple(output)  # type: ignore[return-value]


def contraction_rank(t: Sequence[int], q: int) -> int:
    # The two alternating slot contractions used by the rank stratification.
    w00 = (t[1] - t[2]) % q
    w01 = (t[1] - t[4]) % q
    w10 = (t[5] - t[6]) % q
    w11 = (t[3] - t[6]) % q
    if not any((w00, w01, w10, w11)):
        return 0
    if (w00 * w11 - w01 * w10) % q:
        return 2
    return 1


def verify_field(q: int) -> dict[str, object]:
    pure = pure_cubes(q)
    group = [(g, s) for g in gl2(q) for s in range(1, q)]
    expected_count = q * q
    if len(pure) != expected_count:
        raise AssertionError((q, len(pure), expected_count))
    if any(contraction_rank(t, q) != 0 for t in pure):
        raise AssertionError(f"pure cube with nonzero contraction over F_{q}")

    action_checks = 0
    for t in pure:
        for g, s in group:
            action_checks += 1
            if transform_tensor(t, g, s, q) not in pure:
                raise AssertionError(f"pure-cube locus not invariant over F_{q}")

    base = tensor_cube((1, 0), q)
    nonzero_orbit = {
        transform_tensor(base, g, s, q) for g, s in group
    }
    if nonzero_orbit != pure - {(0,) * 8}:
        raise AssertionError(f"nonzero pure cubes not transitive over F_{q}")

    return {
        "field": f"F_{q}",
        "group_order_GL2_times_scalars": len(group),
        "pure_cube_tensors": len(pure),
        "nonzero_pure_cube_tensors": len(pure) - 1,
        "strict_orbits_on_decomposable_locus": 2,
        "all_contraction_ranks": [0],
        "action_invariance_checks": action_checks,
        "nonzero_transitivity_checks": len(group),
    }


def verify_f2_dependency() -> dict[str, object]:
    data = json.loads(F2_FACTORS.read_text(encoding="utf-8"))
    zero_block = [
        item
        for item in data["decomposable_target_orbits"]
        if item["dx"] == "0" and item["dy"] == "0"
    ]
    states = sorted(item["state"] for item in zero_block)
    differentials = sorted(item["dz"] for item in zero_block)
    if states != [0, 1024] or differentials != ["0", "xxx"]:
        raise AssertionError((states, differentials))
    return {
        "path": str(F2_FACTORS),
        "sha256": sha256(F2_FACTORS),
        "decomposable_zero_block_states": states,
        "decomposable_zero_block_dz": differentials,
        "count": len(zero_block),
    }


def build_certificate() -> dict[str, object]:
    return {
        "schema": "CodexAIGC.zero-block-coproduct-boundary.v1",
        "status": "prose_proof_supported_by_exact_finite_regression",
        "theorem": {
            "profile": [1, 1, 2],
            "block": "minimal zero multiplication",
            "criterion": (
                "decomposable iff tau=0 or tau belongs to L^tensor3 "
                "for a one-dimensional subspace L of V"
            ),
            "nonzero_form": "tau=c*v^tensor3 with c!=0 and v!=0",
            "orbit_consequence": "exactly two decomposable strict orbits in this block",
            "rank_consequence": "rank(W_tau)=1 or 2 implies coproduct-indecomposable",
            "characteristic_restriction": "none",
        },
        "proof_partition": {
            "possible_nontrivial_splits": ["(1)+(1,2)", "(1,1)+(2)"],
            "split_1_plus_12": "the factor containing z permits dz only in L^tensor3",
            "split_11_plus_2": "the factor containing z has no weight-three word, so dz=0",
            "converse": "the displayed differentials are factorwise and hence free products",
        },
        "finite_field_checks": [verify_field(q) for q in (2, 3, 5, 7)],
        "f2_frozen_enumeration": verify_f2_dependency(),
        "not_formalized": [
            "the universal property of the DG free product",
            "the argument that every coproduct splitting induces a partition of indecomposables",
            "the general-field theorem beyond the exact finite regressions",
        ],
    }


def check_manifest() -> None:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    if manifest.get("schema") != "CodexAIGC.manifest.v1":
        raise AssertionError("unexpected manifest schema")
    for item in manifest["files"]:
        path = HERE / item["name"]
        if len(path.read_bytes()) != item["bytes"]:
            raise AssertionError(f"byte mismatch: {path.name}")
        if sha256(path) != item["sha256"]:
            raise AssertionError(f"hash mismatch: {path.name}")
    dependency = manifest["dependencies"][0]
    if Path(dependency["path"]).resolve() != F2_FACTORS.resolve():
        raise AssertionError("dependency path mismatch")
    if sha256(F2_FACTORS) != dependency["sha256"]:
        raise AssertionError("dependency hash mismatch")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    built = canonical_json(build_certificate())
    if args.emit:
        print(built.decode("utf-8"), end="")
        return
    if not CERTIFICATE.exists():
        raise SystemExit("certificate missing; use --emit and add it with apply_patch")
    if CERTIFICATE.read_bytes() != built:
        raise AssertionError("certificate differs from exact recomputation")
    check_manifest()
    print("PASS: zero-block coproduct certificate and manifest agree")


if __name__ == "__main__":
    main()

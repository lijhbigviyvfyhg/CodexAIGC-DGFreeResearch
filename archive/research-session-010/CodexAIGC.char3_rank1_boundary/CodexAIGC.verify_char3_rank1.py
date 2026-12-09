"""Exact F_3 regression for the characteristic-three rank-one boundary.

The companion theorem gives the general-field algebraic proof.  This program
uses the full eight tensor coordinates, never the characteristic-not-three
binary-cubic splitting.  It checks the affine P-action formula, every local
orbit, chart overlap, and the complete 3^8/GL_2(F_3) orbit decomposition.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path
from typing import Sequence


HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "CodexAIGC.char3_rank1_certificate.json"
MANIFEST = HERE / "CodexAIGC.manifest.json"

Tensor = tuple[int, int, int, int, int, int, int, int]
Matrix = tuple[tuple[int, int], tuple[int, int]]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_json(value: object) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")


def inv(x: int, p: int) -> int:
    x %= p
    if not x:
        raise ZeroDivisionError
    return pow(x, p - 2, p)


def det(g: Matrix, p: int) -> int:
    return (g[0][0] * g[1][1] - g[0][1] * g[1][0]) % p


def gl2(p: int) -> list[Matrix]:
    answer = []
    for a, b, c, d in itertools.product(range(p), repeat=4):
        g = ((a, b), (c, d))
        if det(g, p):
            answer.append(g)
    return answer


def transform(t: Sequence[int], g: Matrix, scale: int, p: int) -> Tensor:
    out: list[int] = []
    for a, b, c in itertools.product(range(2), repeat=3):
        value = 0
        for i, j, k in itertools.product(range(2), repeat=3):
            value += (
                g[a][i]
                * g[b][j]
                * g[c][k]
                * t[4 * i + 2 * j + k]
            )
        out.append(scale * value % p)
    return tuple(out)  # type: ignore[return-value]


def contraction(t: Sequence[int], p: int) -> Matrix:
    return (
        ((t[1] - t[2]) % p, (t[1] - t[4]) % p),
        ((t[5] - t[6]) % p, (t[3] - t[6]) % p),
    )


def matrix_rank(w: Matrix, p: int) -> int:
    if not any(w[0] + w[1]):
        return 0
    if det(w, p):
        return 2
    return 1


def row_direction(w: Matrix, p: int) -> tuple[int, int]:
    row = w[0] if any(w[0]) else w[1]
    if row[0] % p:
        u = inv(row[0], p)
        return 1, row[1] * u % p
    return 0, 1


def section(
    r0: int, r1: int, a_coord: int, b_coord: int,
    c_coord: int, e_coord: int, p: int,
) -> Tensor:
    return tuple(
        x % p
        for x in (
            a_coord,
            b_coord,
            b_coord - r0,
            c_coord,
            b_coord - r1,
            c_coord,
            c_coord,
            e_coord,
        )
    )  # type: ignore[return-value]


def coordinates(t: Sequence[int]) -> tuple[int, int, int, int]:
    return t[0], t[1], t[6], t[7]


def p_matrix(a: int, b: int) -> Matrix:
    return ((1, a), (0, b))


def local_formula(
    r0: int, r1: int, coords: Sequence[int], a: int, b: int, p: int
) -> tuple[int, int, int, int]:
    aa, bb, cc, ee = coords
    d = (r0 + r1) % p
    return (
        (aa - d * a + a**3 * ee) * inv(b, p) % p,
        (bb - a * cc + a * a * ee) % p,
        b * (cc + a * ee) % p,
        b * b * ee % p,
    )


def square_class(value: int, p: int) -> int:
    return min(value * b * b % p for b in range(1, p))


def orbit_key(
    r0: int, r1: int, coords: Sequence[int], p: int
) -> tuple[object, ...]:
    aa, bb, cc, ee = (x % p for x in coords)
    d = (r0 + r1) % p
    if ee:
        ie = inv(ee, p)
        i_value = (bb - cc * cc * ie) % p
        k_value = (aa + d * cc * ie - cc**3 * ie * ie) % p
        if k_value:
            return "E!=0,K!=0", i_value, k_value * k_value * ee % p
        return "E!=0,K=0", i_value, square_class(ee, p)
    if cc:
        return "E=0,C!=0", (aa * cc - d * bb) % p
    if d:
        return "E=C=0,d!=0", bb
    return "E=C=d=0", bb, int(bool(aa))


def local_audit(r0: int, r1: int, p: int) -> dict[str, object]:
    points = {
        coords
        for coords in itertools.product(range(p), repeat=4)
    }
    group = [(a, b) for a in range(p) for b in range(1, p)]
    action_checks = 0
    for coords in points:
        tensor = section(r0, r1, *coords, p)
        expected_w = ((r0 % p, r1 % p), (0, 0))
        if contraction(tensor, p) != expected_w:
            raise AssertionError("section has wrong contraction")
        for a, b in group:
            action_checks += 1
            actual = transform(tensor, p_matrix(a, b), inv(b, p), p)
            predicted_coords = local_formula(r0, r1, coords, a, b, p)
            if actual != section(r0, r1, *predicted_coords, p):
                raise AssertionError("local affine action formula mismatch")
            if orbit_key(r0, r1, coords, p) != orbit_key(
                r0, r1, predicted_coords, p
            ):
                raise AssertionError("claimed local invariant changed")

    unseen = set(points)
    orbits: list[set[tuple[int, int, int, int]]] = []
    while unseen:
        start = next(iter(unseen))
        orbit = {
            local_formula(r0, r1, start, a, b, p) for a, b in group
        }
        if not orbit <= points:
            raise AssertionError("local orbit left the affine fiber")
        unseen -= orbit
        orbits.append(orbit)
    keys = [orbit_key(r0, r1, next(iter(orbit)), p) for orbit in orbits]
    if len(keys) != len(set(keys)):
        raise AssertionError("orbit key does not separate local orbits")
    expected = 21 if (r0 + r1) % p == 0 else 18
    if len(orbits) != expected:
        raise AssertionError((r0, r1, len(orbits), expected))
    return {
        "row_direction": [r0, r1],
        "d_equals_r0_plus_r1": (r0 + r1) % p,
        "fiber_points": len(points),
        "stabilizer_group_order": len(group),
        "action_formula_checks": action_checks,
        "orbits": len(orbits),
        "orbit_size_histogram": dict(sorted(Counter(map(len, orbits)).items())),
        "stratum_histogram": dict(
            sorted(Counter(str(key[0]) for key in keys).items())
        ),
    }


def chart_overlap_audit(p: int) -> dict[str, int]:
    checks = 0
    invariant_checks = 0
    for t in range(1, p):
        s = inv(t, p)
        h = ((inv(t, p), 0), (0, 1))
        scale = t % p  # det(h)^(-1)
        for coords in itertools.product(range(p), repeat=4):
            tensor0 = section(1, t, *coords, p)
            transformed = transform(tensor0, h, scale, p)
            aa, bb, cc, ee = coords
            coords1 = (
                aa * inv(t * t, p) % p,
                bb * inv(t, p) % p,
                cc,
                ee * t % p,
            )
            if transformed != section(s, 1, *coords1, p):
                raise AssertionError("chart transition mismatch")
            checks += 1
            key0 = orbit_key(1, t, coords, p)
            key1 = orbit_key(s, 1, coords1, p)
            if key0[0] != key1[0]:
                raise AssertionError("stratum changed across charts")
            invariant_checks += 1
    return {"tensor_transition_checks": checks, "stratum_transition_checks": invariant_checks}


def complete_f3_audit() -> dict[str, object]:
    p = 3
    group = gl2(p)
    all_tensors = set(itertools.product(range(p), repeat=8))
    unseen = set(all_tensors)
    rank_orbits: Counter[int] = Counter()
    rank_tensors: Counter[int] = Counter()
    rank_one_directions: Counter[str] = Counter()
    orbit_size_histograms: dict[int, Counter[int]] = {
        0: Counter(), 1: Counter(), 2: Counter()
    }
    while unseen:
        start = next(iter(unseen))
        orbit = {
            transform(start, g, inv(det(g, p), p), p) for g in group
        }
        unseen -= orbit
        rank = matrix_rank(contraction(start, p), p)
        if any(matrix_rank(contraction(t, p), p) != rank for t in orbit):
            raise AssertionError("contraction rank changed on an orbit")
        rank_orbits[rank] += 1
        rank_tensors[rank] += len(orbit)
        orbit_size_histograms[rank][len(orbit)] += 1
        if rank == 1:
            direction = row_direction(contraction(start, p), p)
            if any(row_direction(contraction(t, p), p) != direction for t in orbit):
                raise AssertionError("row direction changed on a rank-one orbit")
            rank_one_directions[str(direction)] += 1
    expected = {0: 6, 1: 75, 2: 81}
    if dict(rank_orbits) != expected:
        raise AssertionError((dict(rank_orbits), expected))
    if sum(rank_orbits.values()) != 162:
        raise AssertionError("wrong total zero-block orbit count")
    if sorted(rank_one_directions.values()) != [18, 18, 18, 21]:
        raise AssertionError(rank_one_directions)
    return {
        "all_tensors": len(all_tensors),
        "effective_GL2_order": len(group),
        "orbits_by_contraction_rank": dict(sorted(rank_orbits.items())),
        "tensors_by_contraction_rank": dict(sorted(rank_tensors.items())),
        "orbit_size_histograms": {
            str(rank): dict(sorted(hist.items()))
            for rank, hist in orbit_size_histograms.items()
        },
        "rank_one_orbits_by_row_direction": dict(sorted(rank_one_directions.items())),
        "total_orbits": sum(rank_orbits.values()),
    }


def build_certificate() -> dict[str, object]:
    p = 3
    local = [
        local_audit(1, 0, p),
        local_audit(1, 1, p),
        local_audit(1, 2, p),
        local_audit(0, 1, p),
    ]
    return {
        "schema": "CodexAIGC.char3-rank1-boundary.v1",
        "status": "prose_proof_supported_by_complete_F3_regression",
        "theorem": {
            "scope": "rank(W)=1 in the zero-product minimal (1,1,2) block",
            "field": "arbitrary field of characteristic 3",
            "special_row": "[r0:r1]=[1:-1] where d=r0+r1=0",
            "generic_row_strata": [
                "E!=0,K!=0: (I,J), J!=0",
                "E!=0,K=0: (I,[E] in k*/(k*)^2)",
                "E=0,C!=0: H=AC-dB",
                "E=C=0,d!=0: B",
            ],
            "special_row_extra": "for every B, A=0 and A!=0 are distinct",
        },
        "local_F3_audits": local,
        "chart_overlap_F3": chart_overlap_audit(p),
        "complete_F3_zero_block": complete_f3_audit(),
        "not_formalized": [
            "the arbitrary-field orbit proof beyond the displayed algebraic normalizations",
            "the quotient-stack gluing over the full projective row line",
            "the rank-zero characteristic-three classification",
        ],
    }


def check_manifest() -> None:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    for item in manifest["files"]:
        path = HERE / item["name"]
        if path.stat().st_size != item["bytes"]:
            raise AssertionError(f"byte mismatch: {path.name}")
        if sha256(path) != item["sha256"]:
            raise AssertionError(f"hash mismatch: {path.name}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    built = canonical_json(build_certificate())
    if args.emit:
        print(built.decode("utf-8"), end="")
        return
    if CERTIFICATE.read_bytes() != built:
        raise AssertionError("certificate differs from exact recomputation")
    check_manifest()
    print("PASS: characteristic-three rank-one certificate and manifest agree")


if __name__ == "__main__":
    main()

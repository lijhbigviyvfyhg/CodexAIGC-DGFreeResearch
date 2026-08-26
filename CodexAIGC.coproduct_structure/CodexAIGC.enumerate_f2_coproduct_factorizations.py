"""Exhaustive coproduct-factorization audit through profile (1,1,2) over F_2.

This program reuses only the already-frozen low-profile DG arithmetic from
``CodexAIGC.enumerate_f2_112.py``.  It independently enumerates the proper
factor profiles (1), (2), (1,1), and (1,2), classifies them under their full
graded automorphism groups, embeds every possible block coproduct into profile
(1,1,2), and then reduces it under the full 96-element automorphism group.

The output answers a deliberately finite question: among the 80 DG-isomorphism
classes of profile (1,1,2), which ones split as a nontrivial coproduct, and can
one class acquire two different multisets of recursively indecomposable factors?
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from collections import defaultdict
from pathlib import Path
from typing import Iterable


HERE = Path(__file__).resolve().parent
DEFAULT_SOURCE = (
    HERE.parent
    / "CodexAIGC.enumeration"
    / "CodexAIGC.enumerate_f2_112.py"
)
DEFAULT_FROZEN = (
    HERE.parent
    / "CodexAIGC.enumeration"
    / "CodexAIGC.f2_112_orbits.json"
)
OUTPUT_JSON = HERE / "CodexAIGC.f2_coproduct_factorizations.json"
OUTPUT_MD = HERE / "CodexAIGC.f2_coproduct_factorizations.zh-CN.md"


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def load_engine(path: Path):
    spec = importlib.util.spec_from_file_location("codexaigc_f2_112_engine", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot import enumeration engine: {path}")
    module = importlib.util.module_from_spec(spec)
    # dataclasses consult sys.modules while decorating GradedAutomorphism.
    import sys

    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def canonical(engine, state: int, group: Iterable[object]) -> int:
    return min(engine.transform_state(state, element) for element in group)


def sorted_signature(parts: Iterable[str]) -> tuple[str, ...]:
    return tuple(sorted(parts))


def state_formula(engine, state: int) -> dict[str, object]:
    dx, dy, dz = engine.decode_state(state)
    return {
        "state": state,
        "dx": engine.polynomial_string(dx, 2),
        "dy": engine.polynomial_string(dy, 2),
        "dz": engine.polynomial_string(dz, 3),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path, default=DEFAULT_SOURCE)
    parser.add_argument("--frozen", type=Path, default=DEFAULT_FROZEN)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()

    source = args.source.resolve()
    frozen = args.frozen.resolve()
    engine = load_engine(source)

    valid112, _stats = engine.enumerate_square_zero_derivations()
    assert len(valid112) == 1096
    canonical112 = {
        state: canonical(engine, state, engine.GROUP) for state in valid112
    }
    orbit_representatives112 = sorted(set(canonical112.values()))
    assert len(orbit_representatives112) == 80

    frozen_payload = json.loads(frozen.read_text(encoding="utf-8"))
    frozen_representatives = sorted(
        int(record["state"]) for record in frozen_payload["orbits"]
    )
    assert orbit_representatives112 == frozen_representatives

    # Profile (1): over F_2 the two square-zero differentials are du=0,u^2.
    rank1_states = (0, 1)
    rank1_signatures = {
        0: ("P1[du=0]",),
        1: ("P1[du=u^2]",),
    }
    rank2_signature = ("P2[dz=0]",)

    # Profile (1,2), embedded on generators (y,z).  Its full automorphism
    # group is z -> z or z+y^2; y is fixed because F_2^x={1}.
    yy_translation = 1 << engine.INDICES[2][(engine.Y, engine.Y)]
    group12 = tuple(
        element
        for element in engine.GROUP
        if element.x_image == 1
        and element.y_image == 2
        and element.z_translation in (0, yy_translation)
    )
    assert len(group12) == 2

    valid12: list[int] = []
    yy_bit = 1 << engine.INDICES[2][(engine.Y, engine.Y)]
    z2_bit = 1 << engine.INDICES[2][(engine.Z,)]
    yyy_bit = 1 << engine.INDICES[3][(engine.Y, engine.Y, engine.Y)]
    yz_bit = 1 << engine.INDICES[3][(engine.Y, engine.Z)]
    zy_bit = 1 << engine.INDICES[3][(engine.Z, engine.Y)]
    for dy_choice in range(4):
        dy = (yy_bit if dy_choice & 1 else 0) ^ (
            z2_bit if dy_choice & 2 else 0
        )
        for dz_choice in range(8):
            dz = (yyy_bit if dz_choice & 1 else 0)
            dz ^= yz_bit if dz_choice & 2 else 0
            dz ^= zy_bit if dz_choice & 4 else 0
            state = engine.encode_state(0, dy, dz)
            if engine.is_square_zero(state):
                valid12.append(state)
    canonical12 = {state: canonical(engine, state, group12) for state in valid12}
    representatives12 = sorted(set(canonical12.values()))

    decompositions12: dict[int, set[tuple[str, ...]]] = defaultdict(set)
    for rank1_state in rank1_states:
        state = engine.encode_state(0, rank1_state * yy_bit, 0)
        representative = canonical12[state]
        decompositions12[representative].add(
            sorted_signature(rank1_signatures[rank1_state] + rank2_signature)
        )

    signatures12: dict[int, set[tuple[str, ...]]] = {}
    for index, representative in enumerate(representatives12):
        if representative in decompositions12:
            signatures12[representative] = decompositions12[representative]
        else:
            signatures12[representative] = {(f"P12-atom[{index}]",)}
    assert all(len(signatures) == 1 for signatures in signatures12.values())

    # Profile (1,1), the standard two-generator layer.  Translation of z is
    # irrelevant because z is absent; the full factor group is GL_2(F_2).
    group11 = tuple(
        element for element in engine.GROUP if element.z_translation == 0
    )
    assert len(group11) == 6
    valid11: list[int] = []
    for dx in range(16):
        for dy in range(16):
            state = engine.encode_state(dx, dy, 0)
            if engine.is_square_zero(state):
                valid11.append(state)
    assert len(valid11) == 28
    canonical11 = {state: canonical(engine, state, group11) for state in valid11}
    representatives11 = sorted(set(canonical11.values()))
    assert len(representatives11) == 8

    decompositions11: dict[int, set[tuple[str, ...]]] = defaultdict(set)
    xx_bit = 1 << engine.INDICES[2][(engine.X, engine.X)]
    for left_type, right_type in ((0, 0), (0, 1), (1, 1)):
        state = engine.encode_state(
            left_type * xx_bit,
            right_type * yy_bit,
            0,
        )
        representative = canonical11[state]
        decompositions11[representative].add(
            sorted_signature(
                rank1_signatures[left_type] + rank1_signatures[right_type]
            )
        )

    signatures11: dict[int, set[tuple[str, ...]]] = {}
    for index, representative in enumerate(representatives11):
        if representative in decompositions11:
            signatures11[representative] = decompositions11[representative]
        else:
            signatures11[representative] = {(f"P11-atom[{index}]",)}
    assert all(len(signatures) == 1 for signatures in signatures11.values())

    # Every nontrivial profile split of (1,1,2), up to swapping factors, is
    # (1)+(1,2) or (1,1)+(2).  Enumerate all block sums of both kinds.
    overall_signatures: dict[int, set[tuple[str, ...]]] = defaultdict(set)
    witnesses: dict[int, list[dict[str, object]]] = defaultdict(list)

    for rank1_state in rank1_states:
        for factor12 in representatives12:
            _zero_dx, dy, dz = engine.decode_state(factor12)
            block_state = engine.encode_state(rank1_state * xx_bit, dy, dz)
            assert engine.is_square_zero(block_state)
            overall = canonical112[block_state]
            for factor_signature in signatures12[factor12]:
                signature = sorted_signature(
                    rank1_signatures[rank1_state] + factor_signature
                )
                overall_signatures[overall].add(signature)
            witnesses[overall].append(
                {
                    "split": "(1)+(1,2)",
                    "rank1_type": rank1_state,
                    "factor12_state": factor12,
                    "block_state": block_state,
                }
            )

    for factor11 in representatives11:
        block_state = factor11
        assert engine.is_square_zero(block_state)
        overall = canonical112[block_state]
        for factor_signature in signatures11[factor11]:
            signature = sorted_signature(factor_signature + rank2_signature)
            overall_signatures[overall].add(signature)
        witnesses[overall].append(
            {
                "split": "(1,1)+(2)",
                "factor11_state": factor11,
                "block_state": block_state,
            }
        )

    ambiguous = {
        state: sorted(list(signatures))
        for state, signatures in overall_signatures.items()
        if len(signatures) > 1
    }
    decomposable_representatives = sorted(overall_signatures)

    payload = {
        "conventions": {
            "field": "F2",
            "differential_degree": 1,
            "isomorphism": "degree-preserving unital DG-algebra isomorphism",
            "coproduct": "free product over F2, embedded as block differential",
            "factorization_equivalence": "multiset of DG-isomorphism classes",
        },
        "source": {
            "engine": str(source),
            "engine_sha256": sha256(source),
            "frozen_orbits": str(frozen),
            "frozen_orbits_sha256": sha256(frozen),
        },
        "proper_profiles": {
            "(1)": {"raw_square_zero": 2, "orbits": 2},
            "(2)": {"raw_square_zero": 1, "orbits": 1},
            "(1,1)": {
                "raw_square_zero": len(valid11),
                "orbits": len(representatives11),
                "decomposable_orbits": len(decompositions11),
            },
            "(1,2)": {
                "raw_square_zero": len(valid12),
                "orbits": len(representatives12),
                "decomposable_orbits": len(decompositions12),
            },
        },
        "target_profile": {
            "profile": "(1,1,2)",
            "raw_square_zero": len(valid112),
            "orbits": len(orbit_representatives112),
            "block_witnesses": sum(len(items) for items in witnesses.values()),
            "decomposable_orbits": len(decomposable_representatives),
            "indecomposable_orbits": len(orbit_representatives112)
            - len(decomposable_representatives),
            "ambiguous_atomic_factorizations": len(ambiguous),
        },
        "factor12_representatives": [
            {
                **state_formula(engine, representative),
                "atomic_signatures": [list(s) for s in sorted(signatures12[representative])],
            }
            for representative in representatives12
        ],
        "factor11_representatives": [
            {
                **state_formula(engine, representative),
                "atomic_signatures": [list(s) for s in sorted(signatures11[representative])],
            }
            for representative in representatives11
        ],
        "decomposable_target_orbits": [
            {
                **state_formula(engine, representative),
                "atomic_signatures": [
                    list(s) for s in sorted(overall_signatures[representative])
                ],
                "witnesses": witnesses[representative],
            }
            for representative in decomposable_representatives
        ],
        "ambiguous_target_orbits": {
            str(state): [list(signature) for signature in signatures]
            for state, signatures in ambiguous.items()
        },
    }

    summary = payload["target_profile"]
    markdown = f"""# F₂ 上 profile (1,1,2) 的 coproduct 分解穷举

## 结论

- 冻结全集：{summary['raw_square_zero']} 个平方零微分、{summary['orbits']} 个 DG-同构轨道。
- proper factor profiles：`(1)` 有 2 类，`(2)` 有 1 类，`(1,1)` 有 {len(representatives11)} 类，`(1,2)` 有 {len(representatives12)} 类。
- 两种且仅有的非平凡 profile 切分（忽略因子次序）是 `(1)+(1,2)` 与 `(1,1)+(2)`。
- 全部 block-sum 见证共 {summary['block_witnesses']} 个，落在 {summary['decomposable_orbits']} 个可分解的 `(1,1,2)` 轨道上；其余 {summary['indecomposable_orbits']} 个轨道是 coproduct-不可分解的。
- 将 proper factors 递归拆到不可分解因子以后，出现不同因子多重集的目标轨道数为 **{summary['ambiguous_atomic_factorizations']}**。

因此，在列出的五个 profiles 内，coproduct 分解的不可分解因子多重集是唯一的；这同时排除了等式两端总 profile 为 `(1,1,2)` 的 cancellation 反例。它是穷举定理，不是一般 weighted DG free algebra 的 Krull–Schmidt 定理。

## 完备性说明

对 tensor DG algebra，`Q(A)=A_+/(A_+)²` 的分次维数在 coproduct 下相加。因此任何 `(1,1,2)` 的非平凡 coproduct 分解必定诱导上述两种 profile 切分之一。程序分别穷举 proper profiles 的所有平方零微分并除以其完整分次自同构群，再把每一个因子对 block-embed 到 `(1,1,2)`，最后用冻结实现的完整 96 元三角自同构群归约。这不是仅用同调或秩不变量筛选，而是逐轨道比较。

## 复现

```powershell
python "{Path(__file__).resolve()}"
python "{Path(__file__).resolve()}" --check-only
```

机器可读明细写在 `CodexAIGC.f2_coproduct_factorizations.json`。
"""

    rendered_json = json.dumps(payload, ensure_ascii=False, indent=2) + "\n"
    if args.check_only:
        assert OUTPUT_JSON.read_text(encoding="utf-8") == rendered_json
        assert OUTPUT_MD.read_text(encoding="utf-8") == markdown
    else:
        OUTPUT_JSON.write_text(rendered_json, encoding="utf-8")
        OUTPUT_MD.write_text(markdown, encoding="utf-8")

    print(json.dumps(payload["proper_profiles"], ensure_ascii=False, sort_keys=True))
    print(json.dumps(summary, ensure_ascii=False, sort_keys=True))
    print(f"ambiguous={len(ambiguous)}")


if __name__ == "__main__":
    main()

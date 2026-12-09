#!/usr/bin/env python3
"""Independent literal-word verifier for the next F2 weighted-profile census.

This program deliberately does not import the primary enumerator.  A
polynomial is a frozenset of literal strings, addition is symmetric
difference, multiplication is string concatenation, and automorphisms are
literal substitution maps.  Only the frozen JSON interface is shared.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path


HERE = Path(__file__).resolve().parent
PRIMARY = HERE / "CodexAIGC.f2_next_profiles_orbits.json"
EQUATIONS = HERE / "CodexAIGC.f2_next_profiles_equations.json"
OUTPUT = HERE / "CodexAIGC.independent_verification.json"

NAMES = ("x", "y", "z", "w")
PROFILES = (
    (1,), (2,), (3,),
    (1, 2), (1, 3), (2, 2), (2, 3), (3, 3),
    (1, 2, 3), (1, 3, 3), (2, 2, 3), (2, 3, 3), (3, 3, 3),
    (2, 3, 3, 3),
)
TARGETS = (
    (1, 3), (2, 3), (2, 2, 3), (2, 3, 3),
    (1, 3, 3), (1, 2, 3), (2, 3, 3, 3),
)

Poly = frozenset[str]
State = tuple[Poly, ...]
Automorphism = tuple[Poly, ...]


def key(profile: tuple[int, ...]) -> str:
    return "(" + ",".join(map(str, profile)) + ")"


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def plus(*polynomials: Poly) -> Poly:
    answer: set[str] = set()
    for polynomial in polynomials:
        answer.symmetric_difference_update(polynomial)
    return frozenset(answer)


def times(left: Poly, right: Poly) -> Poly:
    answer: set[str] = set()
    for first in left:
        for second in right:
            word = first + second
            if word in answer:
                answer.remove(word)
            else:
                answer.add(word)
    return frozenset(answer)


def binary_rank(columns: tuple[int, ...], dimension: int) -> int:
    span = {0}
    for column in columns:
        span |= {value ^ column for value in tuple(span)}
    size = len(span)
    rank = 0
    while (1 << rank) < size:
        rank += 1
    assert 1 << rank == size
    return rank


def invertible_columns(dimension: int) -> tuple[tuple[int, ...], ...]:
    return tuple(
        columns
        for columns in itertools.product(range(1 << dimension), repeat=dimension)
        if binary_rank(columns, dimension) == dimension
    )


class LiteralModel:
    def __init__(self, profile: tuple[int, ...]):
        self.profile = profile
        self.names = NAMES[: len(profile)]
        self.weight = dict(zip(self.names, profile))
        self._cache = {0: ("",)}
        self.max_degree = max(profile) + 2
        self.bases = {degree: self.words(degree) for degree in range(self.max_degree + 1)}
        self.index = {degree: {word: i for i, word in enumerate(words)} for degree, words in self.bases.items()}
        self.widths = tuple(len(self.bases[d + 1]) for d in profile)
        offsets = []
        total = 0
        for width in self.widths:
            offsets.append(total)
            total += width
        self.offsets = tuple(offsets)
        self.bits = total
        self.group = self.automorphisms()
        self.group_numbers = {self.auto_number(auto): i for i, auto in enumerate(self.group)}
        assert len(self.group_numbers) == len(self.group)
        self.identity = tuple(frozenset((name,)) for name in self.names)
        self.identity_index = self.group.index(self.identity)
        self.composition = self.composition_table()
        self.inverse = self.inverse_table()
        self.actions: list[list[int]] | None = None

    def words(self, degree: int) -> tuple[str, ...]:
        if degree < 0:
            return ()
        if degree in self._cache:
            return self._cache[degree]
        answer = []
        for name in self.names:
            for tail in self.words(degree - self.weight[name]):
                answer.append(name + tail)
        self._cache[degree] = tuple(answer)
        return self._cache[degree]

    def state(self, number: int) -> State:
        return tuple(
            frozenset(word for bit, word in enumerate(self.bases[degree + 1]) if (number >> (offset + bit)) & 1)
            for degree, width, offset in zip(self.profile, self.widths, self.offsets)
        )

    def state_number(self, state: State) -> int:
        answer = 0
        for polynomial, degree, offset in zip(state, self.profile, self.offsets):
            assert polynomial <= frozenset(self.bases[degree + 1])
            for bit, word in enumerate(self.bases[degree + 1]):
                if word in polynomial:
                    answer |= 1 << (offset + bit)
        return answer

    def differential_word(self, word: str, state: State) -> Poly:
        images = dict(zip(self.names, state))
        answer: set[str] = set()
        for position, letter in enumerate(word):
            for replacement in images[letter]:
                target = word[:position] + replacement + word[position + 1 :]
                if target in answer:
                    answer.remove(target)
                else:
                    answer.add(target)
        return frozenset(answer)

    def differential(self, polynomial: Poly, state: State) -> Poly:
        return plus(*(self.differential_word(word, state) for word in polynomial))

    def square_zero(self, state: State) -> bool:
        return all(not self.differential(image, state) for image in state)

    def substitute_word(self, word: str, auto: Automorphism) -> Poly:
        images = dict(zip(self.names, auto))
        answer = frozenset(("",))
        for letter in word:
            answer = times(answer, images[letter])
        return answer

    def substitute(self, polynomial: Poly, auto: Automorphism) -> Poly:
        return plus(*(self.substitute_word(word, auto) for word in polynomial))

    def compose(self, outer: Automorphism, inner: Automorphism) -> Automorphism:
        return tuple(self.substitute(image, outer) for image in inner)

    def auto_number(self, auto: Automorphism) -> tuple[int, ...]:
        return tuple(
            sum((word in polynomial) << bit for bit, word in enumerate(self.bases[degree]))
            for polynomial, degree in zip(auto, self.profile)
        )

    def automorphisms(self) -> tuple[Automorphism, ...]:
        blocks = []
        for degree in sorted(set(self.profile)):
            generators = tuple(i for i, d in enumerate(self.profile) if d == degree)
            decomposable = tuple(word for word in self.bases[degree] if len(word) > 1)
            options = []
            for columns in invertible_columns(len(generators)):
                for shift in range(1 << (len(generators) * len(decomposable))):
                    images = []
                    for column in range(len(generators)):
                        terms = {
                            self.names[generators[row]]
                            for row in range(len(generators))
                            if (columns[column] >> row) & 1
                        }
                        for j, word in enumerate(decomposable):
                            if (shift >> (column * len(decomposable) + j)) & 1:
                                terms.add(word)
                        images.append(frozenset(terms))
                    options.append(tuple(images))
            blocks.append((degree, generators, tuple(options)))
        answer = []
        for selected in itertools.product(*(block[2] for block in blocks)):
            images: list[Poly] = [frozenset()] * len(self.profile)
            for (_, generators, _), block_images in zip(blocks, selected):
                for generator, image in zip(generators, block_images):
                    images[generator] = image
            answer.append(tuple(images))
        return tuple(sorted(set(answer), key=self.auto_number))

    def composition_table(self) -> tuple[tuple[int, ...], ...]:
        lookup = {auto: i for i, auto in enumerate(self.group)}
        rows = []
        for outer in self.group:
            row = []
            for inner in self.group:
                result = self.compose(outer, inner)
                assert result in lookup
                row.append(lookup[result])
            rows.append(tuple(row))
        return tuple(rows)

    def inverse_table(self) -> tuple[int, ...]:
        answer = []
        for i in range(len(self.group)):
            candidates = [
                j for j in range(len(self.group))
                if self.composition[i][j] == self.identity_index
                and self.composition[j][i] == self.identity_index
            ]
            assert len(candidates) == 1
            answer.append(candidates[0])
        return tuple(answer)

    def conjugate(self, number: int, group_index: int) -> int:
        state = self.state(number)
        outer = self.group[group_index]
        inverse = self.group[self.inverse[group_index]]
        result = []
        for inverse_image in inverse:
            result.append(self.substitute(self.differential(inverse_image, state), outer))
        return self.state_number(tuple(result))

    def action_table(self) -> list[list[int]]:
        if self.actions is None:
            self.actions = [
                [self.conjugate(number, g) for number in range(1 << self.bits)]
                for g in range(len(self.group))
            ]
        return self.actions


def splits(profile: tuple[int, ...]):
    answer = set()
    positions = range(len(profile))
    for size in range(1, len(profile)):
        for chosen in itertools.combinations(positions, size):
            selected = set(chosen)
            left = tuple(profile[i] for i in positions if i in selected)
            right = tuple(profile[i] for i in positions if i not in selected)
            answer.add(tuple(sorted((left, right))))
    return tuple(sorted(answer))


def literal_embedding(source: LiteralModel, target: LiteralModel, used: dict[int, int]) -> dict[str, str]:
    positions = {degree: [i for i, d in enumerate(target.profile) if d == degree] for degree in set(target.profile)}
    local: Counter[int] = Counter()
    mapping = {}
    for source_index, degree in enumerate(source.profile):
        target_index = positions[degree][used.get(degree, 0) + local[degree]]
        mapping[source.names[source_index]] = target.names[target_index]
        local[degree] += 1
    for degree, amount in local.items():
        used[degree] = used.get(degree, 0) + amount
    return mapping


def block_number(
    left_model: LiteralModel,
    left_number: int,
    right_model: LiteralModel,
    right_number: int,
    target_model: LiteralModel,
) -> int:
    used: dict[int, int] = {}
    left_map = literal_embedding(left_model, target_model, used)
    right_map = literal_embedding(right_model, target_model, used)
    images: list[set[str]] = [set() for _ in target_model.profile]
    target_index = {name: i for i, name in enumerate(target_model.names)}
    for model, number, mapping in (
        (left_model, left_number, left_map),
        (right_model, right_number, right_map),
    ):
        for source_name, polynomial in zip(model.names, model.state(number)):
            destination = target_index[mapping[source_name]]
            images[destination].update("".join(mapping[letter] for letter in word) for word in polynomial)
    return target_model.state_number(tuple(frozenset(image) for image in images))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    equations = json.loads(EQUATIONS.read_text(encoding="utf-8"))["profiles"]

    models: dict[tuple[int, ...], LiteralModel] = {}
    valid: dict[tuple[int, ...], tuple[int, ...]] = {}
    reps: dict[tuple[int, ...], tuple[int, ...]] = {}
    canonical: dict[tuple[int, ...], dict[int, int]] = {}
    signatures: dict[tuple[int, ...], dict[int, set[tuple[str, ...]]]] = {}
    reports = {}

    for profile in sorted(PROFILES, key=lambda p: (len(p), p)):
        model = LiteralModel(profile)
        models[profile] = model
        actions = model.action_table()

        # Exhaustive group-action law on every raw differential.
        for outer in range(len(model.group)):
            for inner in range(len(model.group)):
                composed = model.composition[outer][inner]
                for number in range(1 << model.bits):
                    assert actions[outer][actions[inner][number]] == actions[composed][number]

        valid_numbers = tuple(number for number in range(1 << model.bits) if model.square_zero(model.state(number)))
        valid[profile] = valid_numbers
        valid_set = set(valid_numbers)

        # Independently evaluate the primary ANF equations on all candidates.
        equation_list = equations[key(profile)]["equations"]
        assert len(equation_list) == sum(len(model.bases[d + 2]) for d in profile)
        for number in range(1 << model.bits):
            holds = True
            for equation in equation_list:
                value = 0
                for monomial in equation["monomials"]:
                    term = 1
                    for parameter in monomial:
                        term &= (number >> parameter) & 1
                    value ^= term
                if value:
                    holds = False
                    break
            assert holds == (number in valid_set)

        unseen = set(valid_numbers)
        profile_reps = []
        lookup = {}
        orbit_sizes = []
        stabilizers = []
        while unseen:
            seed = min(unseen)
            orbit = sorted({actions[g][seed] for g in range(len(model.group))})
            assert set(orbit) <= valid_set
            representative = min(orbit)
            profile_reps.append(representative)
            orbit_sizes.append(len(orbit))
            stabilizers.append(len(model.group) // len(orbit))
            for number in orbit:
                lookup[number] = representative
            unseen.difference_update(orbit)
        profile_reps = sorted(profile_reps)
        reps[profile] = tuple(profile_reps)
        canonical[profile] = lookup

        fixed_counts = [sum(actions[g][number] == number for number in valid_numbers) for g in range(len(model.group))]
        assert sum(fixed_counts) == len(model.group) * len(profile_reps)

        frozen = primary["profiles"][key(profile)]
        assert len(valid_numbers) == frozen["square_zero_states"]
        assert len(model.group) == frozen["automorphism_group"]["order"]
        assert len(profile_reps) == frozen["orbits"]
        assert Counter(orbit_sizes) == Counter({int(k): v for k, v in frozen["orbit_size_histogram"].items()})
        assert Counter(stabilizers) == Counter({int(k): v for k, v in frozen["stabilizer_size_histogram"].items()})
        assert Counter(fixed_counts) == Counter(item["fixed_square_zero"] for item in frozen["burnside"])
        assert hashlib.sha256(",".join(map(str, valid_numbers)).encode()).hexdigest() == frozen["square_zero_state_list_sha256"]

        # Recursive coproduct factorization, implemented with literal renaming.
        decompositions: dict[int, set[tuple[str, ...]]] = defaultdict(set)
        for left_profile, right_profile in splits(profile):
            for i, left_rep in enumerate(reps[left_profile]):
                for j, right_rep in enumerate(reps[right_profile]):
                    if left_profile == right_profile and j < i:
                        continue
                    block = block_number(
                        models[left_profile], left_rep,
                        models[right_profile], right_rep,
                        model,
                    )
                    target_rep = lookup[block]
                    for left_signature in signatures[left_profile][left_rep]:
                        for right_signature in signatures[right_profile][right_rep]:
                            decompositions[target_rep].add(tuple(sorted(left_signature + right_signature)))
        profile_signatures = {}
        for index, representative in enumerate(profile_reps):
            profile_signatures[representative] = decompositions.get(
                representative,
                {(f"Atom{key(profile)}[{index}]",)},
            )
        signatures[profile] = profile_signatures

        frozen_factor = frozen["factorization"]
        assert len(decompositions) == frozen_factor["decomposable_orbits"]
        assert len(profile_reps) - len(decompositions) == frozen_factor["indecomposable_orbits"]
        assert sum(len(value) > 1 for value in profile_signatures.values()) == frozen_factor["ambiguous_atomic_factorization_orbits"]
        frozen_signatures = {
            record["state"]: {tuple(signature) for signature in record["atomic_signatures"]}
            for record in frozen["orbit_records"]
        }
        assert profile_signatures == frozen_signatures

        reports[key(profile)] = {
            "raw_states_checked": 1 << model.bits,
            "square_zero_states": len(valid_numbers),
            "group_order": len(model.group),
            "action_law_ordered_group_pairs_per_state": len(model.group) ** 2,
            "orbits": len(profile_reps),
            "burnside_fixed_sum": sum(fixed_counts),
            "decomposable_orbits": len(decompositions),
            "ambiguous_atomic_factorizations": sum(len(value) > 1 for value in profile_signatures.values()),
        }
        print(key(profile), "PASS", reports[key(profile)])

    # Independent bounded cancellation search.
    stabilization_maps = 0
    counterexamples = []
    for target_profile in TARGETS:
        oriented = set()
        for left, right in splits(target_profile):
            oriented.add((left, right))
            oriented.add((right, left))
        for varying_profile, common_profile in sorted(oriented):
            for common_rep in reps[common_profile]:
                stabilization_maps += 1
                fibers: dict[int, list[int]] = defaultdict(list)
                for varying_rep in reps[varying_profile]:
                    block = block_number(
                        models[varying_profile], varying_rep,
                        models[common_profile], common_rep,
                        models[target_profile],
                    )
                    fibers[canonical[target_profile][block]].append(varying_rep)
                for target_rep, values in fibers.items():
                    if len(values) > 1:
                        counterexamples.append((target_profile, varying_profile, common_profile, common_rep, target_rep, tuple(values)))
    assert stabilization_maps == primary["cancellation"]["stabilization_maps_checked"]
    assert len(counterexamples) == primary["cancellation"]["counterexample_count"]

    result = {
        "status": "PASS",
        "implementation_independence": "does not import primary; literal-word frozenset polynomials and literal substitution",
        "primary_sha256": sha256(PRIMARY),
        "equations_sha256": sha256(EQUATIONS),
        "profiles": reports,
        "cancellation": {
            "target_profiles": [key(profile) for profile in TARGETS],
            "stabilization_maps_checked": stabilization_maps,
            "counterexample_count": len(counterexamples),
            "finite_window_only": True,
        },
    }
    result["certificate_sha256"] = hashlib.sha256(
        json.dumps(result, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    if not args.check_only:
        OUTPUT.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print("PASS", result["certificate_sha256"])


if __name__ == "__main__":
    main()

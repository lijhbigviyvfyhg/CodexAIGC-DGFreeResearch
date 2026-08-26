#!/usr/bin/env python3
"""Exact next-window census for weighted connected DG tensor algebras over F2.

This primary implementation uses integer bit masks for polynomials.  It builds
weighted word bases, all degree-one derivations, the complete triangular
graded-automorphism group, square-zero equations, exact group orbits,
Burnside/stabilizer certificates, every proper-profile coproduct split,
recursive atomic-factor multisets, and a bounded cancellation search.

No claim outside PROFILES and CANCELLATION_TARGETS is made.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Iterable, Iterator


HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "CodexAIGC.f2_next_profiles_orbits.json"
EQUATIONS_OUTPUT = HERE / "CodexAIGC.f2_next_profiles_equations.json"
SUMMARY_OUTPUT = HERE / "CodexAIGC.f2_next_profiles_summary.zh-CN.md"

NAMES = ("x", "y", "z", "w")

# All profiles needed to close the selected targets under proper coproduct
# factors.  (1,2) is a small already-known regression/factor profile.
PROFILES = (
    (1,), (2,), (3,),
    (1, 2), (1, 3), (2, 2), (2, 3), (3, 3),
    (1, 2, 3), (1, 3, 3), (2, 2, 3), (2, 3, 3), (3, 3, 3),
    (2, 3, 3, 3),
)

SELECTED_NEW_PROFILES = (
    (1, 3),
    (2, 3),
    (2, 2, 3),
    (2, 3, 3),
    (1, 3, 3),
    (1, 2, 3),
    (2, 3, 3, 3),
)

CANCELLATION_TARGETS = SELECTED_NEW_PROFILES


def profile_key(profile: tuple[int, ...]) -> str:
    return "(" + ",".join(map(str, profile)) + ")"


def sha256_bytes(payload: bytes) -> str:
    return hashlib.sha256(payload).hexdigest()


def set_bits(mask: int) -> Iterator[int]:
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def gf2_rank(columns: tuple[int, ...], dimension: int) -> int:
    vectors = list(columns)
    rank = 0
    for pivot in range(dimension):
        candidate = next((j for j in range(rank, len(vectors)) if (vectors[j] >> pivot) & 1), None)
        if candidate is None:
            continue
        vectors[rank], vectors[candidate] = vectors[candidate], vectors[rank]
        for j in range(len(vectors)):
            if j != rank and ((vectors[j] >> pivot) & 1):
                vectors[j] ^= vectors[rank]
        rank += 1
    return rank


@lru_cache(maxsize=None)
def gl_columns(dimension: int) -> tuple[tuple[int, ...], ...]:
    if dimension == 0:
        return ((),)
    answer = []
    for columns in itertools.product(range(1 << dimension), repeat=dimension):
        if gf2_rank(tuple(columns), dimension) == dimension:
            answer.append(tuple(columns))
    expected = 1
    for j in range(dimension):
        expected *= (1 << dimension) - (1 << j)
    assert len(answer) == expected
    return tuple(answer)


@dataclass(frozen=True, order=True)
class Auto:
    images: tuple[int, ...]


class ProfileModel:
    def __init__(self, profile: tuple[int, ...]):
        self.profile = tuple(profile)
        self.n = len(profile)
        self.names = NAMES[: self.n]
        self.max_degree = max(profile) + 2
        self._words_cache: dict[int, tuple[tuple[int, ...], ...]] = {0: ((),)}
        self.bases = {degree: self.words(degree) for degree in range(self.max_degree + 1)}
        self.indices = {
            degree: {word: index for index, word in enumerate(words)}
            for degree, words in self.bases.items()
        }
        self.image_degrees = tuple(degree + 1 for degree in profile)
        self.widths = tuple(len(self.bases[degree + 1]) for degree in profile)
        offsets = []
        total = 0
        for width in self.widths:
            offsets.append(total)
            total += width
        self.offsets = tuple(offsets)
        self.parameter_bits = total
        self.parameter_names = tuple(
            f"d{self.names[g]}_{self.word_string(word)}"
            for g, degree in enumerate(profile)
            for word in self.bases[degree + 1]
        )
        self.group = self._automorphisms()
        self.group_index = {element: index for index, element in enumerate(self.group)}
        assert len(self.group_index) == len(self.group)
        self.identity = Auto(tuple(1 << self.indices[d][(g,)] for g, d in enumerate(profile)))
        assert self.identity in self.group_index
        self.composition_table = self._composition_table()
        self.inverse_indices = self._inverse_table()
        self.transform_table: list[list[int]] | None = None

    def words(self, degree: int) -> tuple[tuple[int, ...], ...]:
        if degree < 0:
            return ()
        if degree in self._words_cache:
            return self._words_cache[degree]
        answer: list[tuple[int, ...]] = []
        for generator, weight in enumerate(self.profile):
            if weight <= degree:
                for tail in self.words(degree - weight):
                    answer.append((generator,) + tail)
        self._words_cache[degree] = tuple(answer)
        return self._words_cache[degree]

    def word_degree(self, word: tuple[int, ...]) -> int:
        return sum(self.profile[g] for g in word)

    def word_string(self, word: tuple[int, ...]) -> str:
        return "".join(self.names[g] for g in word) or "1"

    def poly_string(self, mask: int, degree: int) -> str:
        if mask == 0:
            return "0"
        return " + ".join(self.word_string(self.bases[degree][i]) for i in set_bits(mask))

    def encode(self, images: Iterable[int]) -> int:
        state = 0
        for image, width, offset in zip(images, self.widths, self.offsets):
            assert 0 <= image < (1 << width)
            state |= image << offset
        return state

    def decode(self, state: int) -> tuple[int, ...]:
        return tuple(
            (state >> offset) & ((1 << width) - 1)
            for width, offset in zip(self.widths, self.offsets)
        )

    def multiply(self, left: int, left_degree: int, right: int, right_degree: int) -> int:
        answer = 0
        target = self.indices[left_degree + right_degree]
        for i in set_bits(left):
            wl = self.bases[left_degree][i]
            for j in set_bits(right):
                answer ^= 1 << target[wl + self.bases[right_degree][j]]
        return answer

    def differential_word(self, word: tuple[int, ...], state: int) -> int:
        images = self.decode(state)
        target_degree = self.word_degree(word) + 1
        target = self.indices[target_degree]
        answer = 0
        for position, generator in enumerate(word):
            image_degree = self.profile[generator] + 1
            for image_index in set_bits(images[generator]):
                replacement = self.bases[image_degree][image_index]
                new_word = word[:position] + replacement + word[position + 1 :]
                answer ^= 1 << target[new_word]
        return answer

    def differential_poly(self, mask: int, degree: int, state: int) -> int:
        answer = 0
        for index in set_bits(mask):
            answer ^= self.differential_word(self.bases[degree][index], state)
        return answer

    def square_zero(self, state: int) -> bool:
        return all(
            self.differential_poly(image, degree + 1, state) == 0
            for image, degree in zip(self.decode(state), self.profile)
        )

    def substitute_word(self, word: tuple[int, ...], automorphism: Auto) -> int:
        answer = 1
        current_degree = 0
        for generator in word:
            image = automorphism.images[generator]
            degree = self.profile[generator]
            answer = self.multiply(answer, current_degree, image, degree)
            current_degree += degree
        return answer

    def substitute_poly(self, mask: int, degree: int, automorphism: Auto) -> int:
        answer = 0
        for index in set_bits(mask):
            answer ^= self.substitute_word(self.bases[degree][index], automorphism)
        return answer

    def compose(self, outer: Auto, inner: Auto) -> Auto:
        return Auto(tuple(
            self.substitute_poly(inner.images[g], self.profile[g], outer)
            for g in range(self.n)
        ))

    def _automorphisms(self) -> tuple[Auto, ...]:
        degree_blocks: list[tuple[int, tuple[int, ...]]] = []
        for degree in sorted(set(self.profile)):
            generators = tuple(i for i, value in enumerate(self.profile) if value == degree)
            decomposable = tuple(i for i, word in enumerate(self.bases[degree]) if len(word) >= 2)
            options: list[tuple[int, ...]] = []
            for columns in gl_columns(len(generators)):
                for shift_bits in range(1 << (len(generators) * len(decomposable))):
                    images = []
                    for column, generator in enumerate(generators):
                        mask = 0
                        for row, target_generator in enumerate(generators):
                            if (columns[column] >> row) & 1:
                                mask ^= 1 << self.indices[degree][(target_generator,)]
                        for local, basis_index in enumerate(decomposable):
                            bit = column * len(decomposable) + local
                            if (shift_bits >> bit) & 1:
                                mask ^= 1 << basis_index
                        images.append(mask)
                    options.append(tuple(images))
            degree_blocks.append((degree, tuple(options)))

        answer: list[Auto] = []
        option_lists = [block[1] for block in degree_blocks]
        for chosen in itertools.product(*option_lists):
            images = [0] * self.n
            for (degree, _), block_images in zip(degree_blocks, chosen):
                generators = tuple(i for i, value in enumerate(self.profile) if value == degree)
                for generator, image in zip(generators, block_images):
                    images[generator] = image
            answer.append(Auto(tuple(images)))
        answer = sorted(set(answer))

        counts = Counter(self.profile)
        shifts = sum(
            multiplicity * (len(self.bases[degree]) - multiplicity)
            for degree, multiplicity in counts.items()
        )
        expected = 1 << shifts
        for multiplicity in counts.values():
            expected *= len(gl_columns(multiplicity))
        assert len(answer) == expected
        return tuple(answer)

    def _composition_table(self) -> tuple[tuple[int, ...], ...]:
        rows = []
        for outer in self.group:
            row = []
            for inner in self.group:
                composition = self.compose(outer, inner)
                assert composition in self.group_index
                row.append(self.group_index[composition])
            rows.append(tuple(row))
        return tuple(rows)

    def _inverse_table(self) -> tuple[int, ...]:
        identity_index = self.group_index[self.identity]
        answer = []
        for i in range(len(self.group)):
            candidates = [
                j for j in range(len(self.group))
                if self.composition_table[i][j] == identity_index
                and self.composition_table[j][i] == identity_index
            ]
            assert len(candidates) == 1
            answer.append(candidates[0])
        return tuple(answer)

    def transform(self, state: int, group_index: int) -> int:
        automorphism = self.group[group_index]
        inverse = self.group[self.inverse_indices[group_index]]
        transformed = []
        for generator in range(self.n):
            preimage = inverse.images[generator]
            degree = self.profile[generator]
            differentiated = self.differential_poly(preimage, degree, state)
            transformed.append(self.substitute_poly(differentiated, degree + 1, automorphism))
        return self.encode(transformed)

    def build_transform_table(self) -> list[list[int]]:
        if self.transform_table is None:
            self.transform_table = [
                [self.transform(state, g) for state in range(1 << self.parameter_bits)]
                for g in range(len(self.group))
            ]
        return self.transform_table

    def group_certificate(self, *, full_action_law: bool = True) -> dict[str, object]:
        table = self.build_transform_table()
        if full_action_law:
            for outer in range(len(self.group)):
                for inner in range(len(self.group)):
                    composed = self.composition_table[outer][inner]
                    for state in range(1 << self.parameter_bits):
                        assert table[outer][table[inner][state]] == table[composed][state]
        composition_payload = json.dumps(self.composition_table, separators=(",", ":")).encode()
        return {
            "order": len(self.group),
            "identity_index": self.group_index[self.identity],
            "unique_two_sided_inverses": True,
            "closed_under_composition": True,
            "composition_table_sha256": sha256_bytes(composition_payload),
            "action_law_full_raw_states": (1 << self.parameter_bits) if full_action_law else 0,
            "action_law_ordered_group_pairs_per_state": len(self.group) ** 2 if full_action_law else 0,
        }

    def auto_record(self, automorphism: Auto) -> dict[str, object]:
        return {
            "images": [
                self.poly_string(image, degree)
                for image, degree in zip(automorphism.images, self.profile)
            ],
            "image_masks": list(automorphism.images),
        }

    def state_record(self, state: int) -> dict[str, object]:
        images = self.decode(state)
        return {
            "state": state,
            "differential": {
                self.names[g]: self.poly_string(images[g], self.profile[g] + 1)
                for g in range(self.n)
            },
            "image_masks": list(images),
        }


# An F2 symbolic polynomial is a frozenset of commutative monomials; each
# monomial is a sorted tuple of parameter indices.  Repeated indices represent
# powers and are intentionally retained.
SymPoly = frozenset[tuple[int, ...]]


def sym_add(*polynomials: SymPoly) -> SymPoly:
    answer: set[tuple[int, ...]] = set()
    for polynomial in polynomials:
        answer.symmetric_difference_update(polynomial)
    return frozenset(answer)


def sym_mul(left: SymPoly, right: SymPoly) -> SymPoly:
    answer: set[tuple[int, ...]] = set()
    for first in left:
        for second in right:
            term = tuple(sorted(first + second))
            if term in answer:
                answer.remove(term)
            else:
                answer.add(term)
    return frozenset(answer)


def symbolic_equations(model: ProfileModel) -> list[dict[str, object]]:
    generator_images: list[dict[tuple[int, ...], SymPoly]] = []
    parameter = 0
    for generator, degree in enumerate(model.profile):
        image = {}
        for word in model.bases[degree + 1]:
            image[word] = frozenset({(parameter,)})
            parameter += 1
        generator_images.append(image)
    assert parameter == model.parameter_bits

    def derivation_word(word: tuple[int, ...]) -> dict[tuple[int, ...], SymPoly]:
        answer: dict[tuple[int, ...], SymPoly] = {}
        for position, generator in enumerate(word):
            for replacement, coefficient in generator_images[generator].items():
                target = word[:position] + replacement + word[position + 1 :]
                new = sym_add(answer.get(target, frozenset()), coefficient)
                if new:
                    answer[target] = new
                elif target in answer:
                    del answer[target]
        return answer

    answer = []
    for generator, degree in enumerate(model.profile):
        d2: dict[tuple[int, ...], SymPoly] = {}
        for source_word, outer_coefficient in generator_images[generator].items():
            for target_word, inner_coefficient in derivation_word(source_word).items():
                coefficient = sym_mul(outer_coefficient, inner_coefficient)
                new = sym_add(d2.get(target_word, frozenset()), coefficient)
                if new:
                    d2[target_word] = new
                elif target_word in d2:
                    del d2[target_word]
        for word in model.bases[degree + 2]:
            polynomial = d2.get(word, frozenset())
            answer.append({
                "generator": model.names[generator],
                "word": model.word_string(word),
                "monomials": [list(term) for term in sorted(polynomial)],
                "polynomial": symbolic_string(polynomial, model.parameter_names),
                "identically_zero": not polynomial,
            })
    return answer


def symbolic_string(polynomial: SymPoly, names: tuple[str, ...]) -> str:
    if not polynomial:
        return "0"
    terms = []
    for monomial in sorted(polynomial, key=lambda item: (len(item), item)):
        counts = Counter(monomial)
        factors = [names[i] if power == 1 else f"{names[i]}^{power}" for i, power in sorted(counts.items())]
        terms.append("*".join(factors))
    return " + ".join(terms)


def evaluate_symbolic(polynomial: list[list[int]], state: int) -> int:
    answer = 0
    for monomial in polynomial:
        value = 1
        for parameter in monomial:
            value &= (state >> parameter) & 1
        answer ^= value
    return answer


@dataclass
class Census:
    model: ProfileModel
    valid: tuple[int, ...]
    representatives: tuple[int, ...]
    canonical: dict[int, int]
    orbit_members: dict[int, tuple[int, ...]]
    equations: list[dict[str, object]]
    group_certificate: dict[str, object]
    burnside: list[dict[str, object]]
    signatures: dict[int, set[tuple[str, ...]]] | None = None
    factorization: dict[str, object] | None = None


def compute_census(profile: tuple[int, ...]) -> Census:
    model = ProfileModel(profile)
    equations = symbolic_equations(model)
    expected_slots = sum(len(model.bases[degree + 2]) for degree in profile)
    assert len(equations) == expected_slots
    valid = tuple(state for state in range(1 << model.parameter_bits) if model.square_zero(state))
    valid_set = set(valid)
    for state in range(1 << model.parameter_bits):
        equations_hold = all(evaluate_symbolic(eq["monomials"], state) == 0 for eq in equations)
        assert equations_hold == (state in valid_set)

    table = model.build_transform_table()
    unseen = set(valid)
    canonical: dict[int, int] = {}
    members: dict[int, tuple[int, ...]] = {}
    while unseen:
        seed = min(unseen)
        orbit = tuple(sorted({table[g][seed] for g in range(len(model.group))}))
        assert set(orbit) <= valid_set
        representative = min(orbit)
        members[representative] = orbit
        for state in orbit:
            canonical[state] = representative
        unseen.difference_update(orbit)
    representatives = tuple(sorted(members))

    burnside = []
    for g, automorphism in enumerate(model.group):
        fixed = sum(table[g][state] == state for state in valid)
        burnside.append({
            "group_index": g,
            **model.auto_record(automorphism),
            "fixed_square_zero": fixed,
        })
    assert sum(item["fixed_square_zero"] for item in burnside) == len(model.group) * len(representatives)

    group_certificate = model.group_certificate(full_action_law=True)
    return Census(
        model=model,
        valid=valid,
        representatives=representatives,
        canonical=canonical,
        orbit_members=members,
        equations=equations,
        group_certificate=group_certificate,
        burnside=burnside,
    )


def profile_splits(profile: tuple[int, ...]) -> tuple[tuple[tuple[int, ...], tuple[int, ...]], ...]:
    n = len(profile)
    answer = set()
    positions = range(n)
    for size in range(1, n):
        for chosen in itertools.combinations(positions, size):
            selected = set(chosen)
            left = tuple(profile[i] for i in positions if i in selected)
            right = tuple(profile[i] for i in positions if i not in selected)
            pair = tuple(sorted((left, right)))
            answer.add(pair)
    return tuple(sorted(answer))


def embedding_map(source: tuple[int, ...], target: tuple[int, ...], used_by_degree: dict[int, int]) -> tuple[int, ...]:
    target_positions = {
        degree: [i for i, value in enumerate(target) if value == degree]
        for degree in set(target)
    }
    answer = []
    local_seen: Counter[int] = Counter()
    for degree in source:
        offset = used_by_degree.get(degree, 0) + local_seen[degree]
        answer.append(target_positions[degree][offset])
        local_seen[degree] += 1
    for degree, amount in local_seen.items():
        used_by_degree[degree] = used_by_degree.get(degree, 0) + amount
    return tuple(answer)


def embed_state(source: Census, state: int, target: Census, generator_map: tuple[int, ...]) -> list[int]:
    target_images = [0] * target.model.n
    for source_generator, source_image in enumerate(source.model.decode(state)):
        source_degree = source.model.profile[source_generator] + 1
        translated = 0
        for index in set_bits(source_image):
            word = source.model.bases[source_degree][index]
            translated_word = tuple(generator_map[g] for g in word)
            translated ^= 1 << target.model.indices[source_degree][translated_word]
        target_images[generator_map[source_generator]] = translated
    return target_images


def block_state(left: Census, left_state: int, right: Census, right_state: int, target: Census) -> int:
    used: dict[int, int] = {}
    left_map = embedding_map(left.model.profile, target.model.profile, used)
    right_map = embedding_map(right.model.profile, target.model.profile, used)
    left_images = embed_state(left, left_state, target, left_map)
    right_images = embed_state(right, right_state, target, right_map)
    images = [a ^ b for a, b in zip(left_images, right_images)]
    state = target.model.encode(images)
    assert state in target.canonical
    return state


def factorize(censuses: dict[tuple[int, ...], Census]) -> None:
    for profile in sorted(censuses, key=lambda p: (len(p), p)):
        census = censuses[profile]
        decompositions: dict[int, set[tuple[str, ...]]] = defaultdict(set)
        witnesses: dict[int, list[dict[str, object]]] = defaultdict(list)
        split_records = []
        for left_profile, right_profile in profile_splits(profile):
            assert left_profile in censuses and right_profile in censuses
            left, right = censuses[left_profile], censuses[right_profile]
            split_witnesses = 0
            for i, left_rep in enumerate(left.representatives):
                for j, right_rep in enumerate(right.representatives):
                    if left_profile == right_profile and j < i:
                        continue
                    block = block_state(left, left_rep, right, right_rep, census)
                    target_rep = census.canonical[block]
                    assert left.signatures is not None and right.signatures is not None
                    for left_signature in left.signatures[left_rep]:
                        for right_signature in right.signatures[right_rep]:
                            signature = tuple(sorted(left_signature + right_signature))
                            decompositions[target_rep].add(signature)
                    witnesses[target_rep].append({
                        "split": f"{profile_key(left_profile)}+{profile_key(right_profile)}",
                        "left_representative": left_rep,
                        "right_representative": right_rep,
                        "block_state": block,
                    })
                    split_witnesses += 1
            split_records.append({
                "left_profile": profile_key(left_profile),
                "right_profile": profile_key(right_profile),
                "block_witnesses": split_witnesses,
            })

        signatures: dict[int, set[tuple[str, ...]]] = {}
        for index, representative in enumerate(census.representatives):
            if representative in decompositions:
                signatures[representative] = decompositions[representative]
            else:
                signatures[representative] = {(f"Atom{profile_key(profile)}[{index}]",)}
        census.signatures = signatures
        ambiguous = {rep: sigs for rep, sigs in signatures.items() if len(sigs) > 1}
        decomposable = set(decompositions)
        census.factorization = {
            "proper_profile_splits": split_records,
            "block_witness_count": sum(len(values) for values in witnesses.values()),
            "decomposable_orbits": len(decomposable),
            "indecomposable_orbits": len(census.representatives) - len(decomposable),
            "ambiguous_atomic_factorization_orbits": len(ambiguous),
            "decomposable_records": [
                {
                    "representative": rep,
                    "atomic_signatures": [list(sig) for sig in sorted(signatures[rep])],
                    "witnesses": witnesses[rep],
                }
                for rep in sorted(decomposable)
            ],
            "ambiguous_records": {
                str(rep): [list(sig) for sig in sorted(sigs)]
                for rep, sigs in sorted(ambiguous.items())
            },
        }


def cancellation_audit(censuses: dict[tuple[int, ...], Census]) -> dict[str, object]:
    maps = []
    counterexamples = []
    for target_profile in CANCELLATION_TARGETS:
        target = censuses[target_profile]
        oriented_splits = set()
        for left, right in profile_splits(target_profile):
            oriented_splits.add((left, right))
            oriented_splits.add((right, left))
        for varying_profile, common_profile in sorted(oriented_splits):
            varying = censuses[varying_profile]
            common = censuses[common_profile]
            for common_rep in common.representatives:
                fibers: dict[int, list[int]] = defaultdict(list)
                for varying_rep in varying.representatives:
                    block = block_state(varying, varying_rep, common, common_rep, target)
                    fibers[target.canonical[block]].append(varying_rep)
                collisions = {
                    target_rep: reps for target_rep, reps in fibers.items() if len(reps) > 1
                }
                record = {
                    "target_profile": profile_key(target_profile),
                    "varying_profile": profile_key(varying_profile),
                    "common_profile": profile_key(common_profile),
                    "common_representative": common_rep,
                    "domain_orbits": len(varying.representatives),
                    "image_orbits": len(fibers),
                    "injective": not collisions,
                }
                maps.append(record)
                for target_rep, reps in collisions.items():
                    counterexamples.append({
                        **record,
                        "target_representative": target_rep,
                        "distinct_varying_representatives": reps,
                    })
    return {
        "scope": [profile_key(p) for p in CANCELLATION_TARGETS],
        "stabilization_maps_checked": len(maps),
        "all_maps": maps,
        "counterexample_count": len(counterexamples),
        "counterexamples": counterexamples,
        "logical_limit": "A zero count is only a theorem for the explicitly listed finite F2 target-profile window.",
    }


def profile_record(census: Census) -> dict[str, object]:
    model = census.model
    orbit_records = []
    for representative in census.representatives:
        orbit = census.orbit_members[representative]
        record = model.state_record(representative)
        record.update({
            "orbit_size": len(orbit),
            "stabilizer_size": len(model.group) // len(orbit),
            "atomic_signatures": [list(sig) for sig in sorted(census.signatures[representative])],
        })
        orbit_records.append(record)
    orbit_histogram = Counter(record["orbit_size"] for record in orbit_records)
    stabilizer_histogram = Counter(record["stabilizer_size"] for record in orbit_records)
    equation_payload = json.dumps(census.equations, sort_keys=True, separators=(",", ":")).encode()
    valid_payload = ",".join(map(str, census.valid)).encode()
    return {
        "profile": profile_key(model.profile),
        "parameter_bits": model.parameter_bits,
        "raw_candidates": 1 << model.parameter_bits,
        "d2_equation_slots": len(census.equations),
        "d2_nonzero_equations": sum(not eq["identically_zero"] for eq in census.equations),
        "equations_sha256": sha256_bytes(equation_payload),
        "square_zero_states": len(census.valid),
        "square_zero_state_list_sha256": sha256_bytes(valid_payload),
        "automorphism_group": census.group_certificate,
        "orbits": len(census.representatives),
        "orbit_size_histogram": dict(sorted(orbit_histogram.items())),
        "stabilizer_size_histogram": dict(sorted(stabilizer_histogram.items())),
        "burnside_fixed_sum": sum(item["fixed_square_zero"] for item in census.burnside),
        "burnside": census.burnside,
        "factorization": census.factorization,
        "orbit_records": orbit_records,
    }


def inventory() -> list[dict[str, object]]:
    covered = {
        (1,), (2,), (1, 1), (1, 2), (1, 1, 2), (1, 2, 2),
    }
    selected = set(SELECTED_NEW_PROFILES)
    answer = []
    for n in range(1, 4):
        for profile in itertools.combinations_with_replacement((1, 2, 3), n):
            model = ProfileModel(profile)
            if profile in covered:
                status = "previously_covered"
            elif profile in selected:
                status = "selected_here"
            elif model.parameter_bits == 0:
                status = "zero_differential_factor_profile"
            else:
                status = "deferred"
            answer.append({
                "profile": profile_key(profile),
                "parameter_bits": model.parameter_bits,
                "raw_candidates": 1 << model.parameter_bits,
                "automorphism_group_order": len(model.group),
                "status": status,
            })
    answer.append({
        "profile": profile_key((2, 3, 3, 3)),
        "parameter_bits": 6,
        "raw_candidates": 64,
        "automorphism_group_order": 168,
        "status": "selected_four_generator_window",
    })
    return answer


def write_summary(result: dict[str, object]) -> None:
    selected_rows = [result["profiles"][profile_key(p)] for p in SELECTED_NEW_PROFILES]
    lines = [
        "# F₂ 下一批 weighted profiles：冻结摘要",
        "",
        "本包精确分类六个新的总生成元不超过 3 的非平凡 profiles，并加入一个四生成元窗口 (2,3,3,3)。",
        "所有结论均为保持权重的严格 DG-代数同构；coproduct 是 F₂ 上自由积。",
        "",
        "| profile | 参数位 | square-zero | 自同构群 | 轨道 | decomposable | atoms | 原子多重集歧义 |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for row in selected_rows:
        fact = row["factorization"]
        lines.append(
            f"| {row['profile']} | {row['parameter_bits']} | {row['square_zero_states']} | "
            f"{row['automorphism_group']['order']} | {row['orbits']} | "
            f"{fact['decomposable_orbits']} | {fact['indecomposable_orbits']} | "
            f"{fact['ambiguous_atomic_factorization_orbits']} |"
        )
    cancellation = result["cancellation"]
    lines.extend([
        "",
        f"在明确列出的七个 target profiles 内，共检查 {cancellation['stabilization_maps_checked']} 个固定公共因子的稳定化映射，"
        f"发现 {cancellation['counterexample_count']} 个 cancellation 反例。",
        "这个数字只属于该有限 F₂ 窗口，绝不外推为一般 weighted cancellation 定理。",
        "",
        "主实现对每个 profile 穷尽全部原始微分、完整三角自同构群、全部群作用律、Burnside 固定点和稳定子；",
        "完整逐轨道数据、方程和复现信息见同目录 JSON/manifest。",
    ])
    SUMMARY_OUTPUT.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()

    censuses: dict[tuple[int, ...], Census] = {}
    for profile in sorted(PROFILES, key=lambda p: (len(p), p)):
        censuses[profile] = compute_census(profile)
        print(
            profile_key(profile),
            "bits", censuses[profile].model.parameter_bits,
            "square-zero", len(censuses[profile].valid),
            "group", len(censuses[profile].model.group),
            "orbits", len(censuses[profile].representatives),
        )
    factorize(censuses)
    cancellation = cancellation_audit(censuses)

    equations_document = {
        "field": "F2",
        "profiles": {
            profile_key(profile): {
                "parameter_names": list(census.model.parameter_names),
                "equation_slots": len(census.equations),
                "equations": census.equations,
            }
            for profile, census in censuses.items()
        },
    }
    result = {
        "schema_version": "1.0",
        "field": "F2",
        "differential_degree": 1,
        "isomorphism": "degree-preserving unital DG-algebra isomorphism",
        "coproduct": "free product over F2 with block differential",
        "inventory": inventory(),
        "selected_new_profiles": [profile_key(p) for p in SELECTED_NEW_PROFILES],
        "profiles": {
            profile_key(profile): profile_record(census)
            for profile, census in censuses.items()
        },
        "cancellation": cancellation,
    }

    # Global digest excludes formatting whitespace.
    result["global_certificate_sha256"] = sha256_bytes(
        json.dumps(result, sort_keys=True, separators=(",", ":")).encode()
    )

    if not args.check_only:
        EQUATIONS_OUTPUT.write_text(json.dumps(equations_document, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        OUTPUT.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        write_summary(result)
    print("cancellation_counterexamples", cancellation["counterexample_count"])
    print("global_certificate_sha256", result["global_certificate_sha256"])


if __name__ == "__main__":
    main()

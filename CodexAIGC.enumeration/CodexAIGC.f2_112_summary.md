# Exact F2 orbit census for generator degrees (1,1,2)

## Conventions

The algebra is the unital tensor algebra `F_2<x,y,z>` with
`|x|=|y|=1`, `|z|=2`; `d` has cohomological degree `+1`, and
isomorphisms are degree-preserving unital DG-algebra isomorphisms.
Minimality is not assumed.

## Exact counts

- Raw derivations: `4194304`.
- Square-zero derivations: `1096`.
- Graded automorphisms: `96`.
- DG-isomorphism classes: `80`.
- Minimal classes (indecomposable rank 0): `78`.
- Nonminimal classes (indecomposable rank 1): `2`.

## Verification gates

- Weighted word-space dimensions: `[1, 2, 5, 12, 29]`.
- Every emitted state passed a direct generator-wise `d^2=0` check.
- 25,000 deterministic random raw states agreed with the membership census.
- The 96 automorphisms passed closure, inverse, identity, orbit-stabilizer,
  and sampled conjugation-action tests.
- Burnside sum of fixed points: `7680`;
  quotient by 96: `80`.

## Boundary

This is an exact finite orbit census for the fixed presentation.  It is
not yet the conceptual weighted analogue of the commutative-algebra
classification, and it is not a quasi-isomorphism classification.

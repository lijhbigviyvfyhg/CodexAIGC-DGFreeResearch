# Binary-cubic boundary literature search log

Date: 2026-08-26 (Asia/Shanghai)

Scope: `rank(W)=0`, binary cubic forms under the twisted action, cubic
algebras, orbit closures/stabilizers, small characteristic, and action-convention
pitfalls. Only primary sources were admitted to the citation set.

## Queries and citation-chain routes

1. Exact target: `arXiv 2212.02120 binary cubic equivalence Cremona`.
   Official arXiv metadata showed that the current version is v4, revised
   2026-07-07, rather than the original v1. Both v1 and v4 PDF/source were
   archived for a formula-level version audit.
2. `binary cubic GL2 orbit closure four orbits stabilizer`.
   Selected Lőrincz--Raicu--Weyman, arXiv:1712.09932v1, because it explicitly
   lists the four complex natural-`GL_2` orbits and closure geometry.
3. `Delone Faddeev twisted GL2 cubic algebra stabilizer discriminant`.
   Selected Bhargava--Shankar--Tsimerman, arXiv:1005.0672v3, because Theorem 9
   and Propositions 10/12 state the correspondence, discriminant equality,
   and stabilizer identification and explicitly extend them to field bases.
4. Citation chain from Cremona and the Delone--Faddeev source to
   fixed-discriminant covariants. Selected Bhargava--Elkies--Shnidman,
   arXiv:1610.05759v1, for explicit Hessian/Jacobian formulas and the classical
   syzygy, including its Hilbert/Schur provenance.
5. `binary cubic rational automorphism group` and Cremona's own citation
   chain. Selected Xiao, arXiv:1610.09208v2, for an independent primary-source
   automorphism calculation.
6. `untwisted binary cubic GL2 moduli`. Selected Kulkarni--Ure,
   arXiv:2103.16691v1, specifically to prevent accidental transfer of results
   from the natural untwisted quotient to the present twisted/scaled action.
7. `binary cubic characteristic 2 characteristic 3 divided powers`.
   No primary source found in this bounded search gave the exact
   `Gamma^3(k^2)` char-3 orbit problem with the present diagonal action.
   Therefore the char-3 filtration and normal forms are recorded as a new
   direct calculation, with finite-field exhaustive certificates rather than
   an unsupported literature attribution.

## Official source endpoints checked

- https://arxiv.org/abs/2212.02120v4
- https://arxiv.org/abs/2212.02120v1
- https://arxiv.org/abs/1712.09932v1
- https://arxiv.org/abs/1005.0672v3
- https://arxiv.org/abs/1610.05759v1
- https://arxiv.org/abs/1610.09208v2
- https://arxiv.org/abs/2103.16691v1

For each selected paper the versioned PDF and arXiv source archive were
downloaded. Layout-preserving text was extracted for all seven PDF versions;
PDF control-code artifacts were removed and form-feed page separators were
replaced by the explicit marker `===== PDF PAGE BREAK =====`. Formula-dense
pages were additionally rendered and visually checked.

## Stopping record

- unique paper titles selected: 6;
- PDF versions downloaded: 7 (Cremona v1 and v4 both retained);
- unique papers read in this session: 6;
- download failures: 0;
- queued: 0.

The search stopped below the arXiv skill's nominal 20-paper target because the
bounded question was exhausted along its three proof routes: orbit geometry,
Delone--Faddeev arithmetic, and automorphism/covariant checks. Additional hits
were either secondary surveys or studied a different group action. The lack of
an exact primary reference for divided powers in characteristic 3 is recorded
as a literature gap, not filled by lowering source quality.

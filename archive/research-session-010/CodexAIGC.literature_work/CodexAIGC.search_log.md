# Literature search and source-verification log

## Scope and date

- Search date: 2026-08-25 (Asia/Shanghai).
- Scope cap: at most 10 read papers, with arXiv/author/publisher primary sources preferred.
- Core questions: standard and weighted DG tensor/free algebras; isomorphism/automorphism; finite-dimensional associative or commutative nonunital variants; 2D/3D and finite-field classifications; A∞/bar–cobar interpretation; DG coproduct/free product.
- Discovery tools: arXiv exact/keyword search and general web index constrained to primary arXiv/publisher pages. Matlas was not needed for the exact-title and standard-term first pass; no Matlas item was used as bibliographic authority.

## Target-work verification

1. Exact arXiv record: <https://arxiv.org/abs/1805.02001v1>
2. Exact v1 PDF endpoint: <https://arxiv.org/pdf/1805.02001v1>
3. Exact v1 source endpoint: <https://arxiv.org/e-print/1805.02001v1>
4. Publisher/DOI record for the later journal article: <https://doi.org/10.1080/00927872.2019.1576187>

Verified metadata: submitted 2018-05-05; only arXiv v1 listed; `math.RA`; 29 pages; MSC 16E45, 16E65, 16W20, 16W50. The source endpoint returned a gzip-compressed single TeX file rather than a tar archive. The downloaded PDF has 29 pages and SHA-256 `35F8123DE3D546E56DFFE532BF53B20329966B301A11E65B4DE310F9A8763234`.

The DOI page identifies the later *Communications in Algebra* publication (volume 47, issue 10, pages 4031–4060). The present audit deliberately uses arXiv v1, as requested. Exact-title searches combined with `error`, `erratum`, `correction`, and `crisscross` found no public correction in the first pass; this is only a negative search result, not evidence that no correction exists.

## Queries issued

The following normalized queries were used; punctuation/capitalization variants were also tried.

1. `"Isomorphism Problem and Homological Properties of DG Free Algebras"`
2. `arXiv 1805.02001v1`
3. `"Isomorphism Problem and Homological Properties of DG Free Algebras" error OR erratum OR correction`
4. `"crisscross ordered" DG algebra`
5. `DG free algebra isomorphism graded automorphism tensor algebra`
6. `classification two dimensional associative algebras nonunital complex`
7. `classification three dimensional associative algebras moduli space`
8. `classification nilpotent associative algebras small dimension finite field F2`
9. `finite-dimensional commutative nonunital algebra classification dimension 3`
10. `moduli space commutative algebras finite rank structure constants GL_n`
11. `weighted graded tensor differential A-infinity coderivation`
12. `tensor coalgebra square-zero coderivation associative algebra A∞`
13. `Adams grading A-infinity Ext relations connected graded`
14. `bar cobar tensor algebra dg coalgebra adjunction`
15. `differential graded algebra free product coproduct associative DG algebras`
16. `"free product" "dg algebras" arXiv`
17. `Hochschild bar construction bialgebra Keller`

## Included primary records

| # | Primary record | Inclusion reason |
|---:|---|---|
| 1 | <https://arxiv.org/abs/1805.02001v1> | Required target; v1 PDF and source both verified. |
| 2 | <https://arxiv.org/abs/0903.5004v1> | Direct complete classification of nonzero 2D complex associative multiplications; strongest target audit comparator. |
| 3 | <https://arxiv.org/abs/0807.3178v1> | 3D complex associative moduli and explicit GL/codifferential language. |
| 4 | <https://arxiv.org/abs/1009.5339v2> | Arbitrary-field nilpotent associative classification; exact `F_q`, hence `F_2`, count in dimension 3. |
| 5 | <https://arxiv.org/abs/math/0608491v2> | Structure-constant/GL quotient framework for finite-rank commutative algebras; clearly marked as unital adjacency. |
| 6 | <https://arxiv.org/abs/math/9910179v2> | Standard tensor-coalgebra coderivation formulation of A∞ structures. |
| 7 | <https://arxiv.org/abs/math/0510508v3> | Bar–cobar adjunction, free underlying cofibrant DG algebras, Hochschild bar bialgebra. |
| 8 | <https://arxiv.org/abs/math/0101097v1> | Infinity-algebra deformation theory and explicit tensor-coalgebra formulas. |
| 9 | <https://arxiv.org/abs/math/0606144v1> | Adams-graded A∞ operations for nonstandard connected gradings. |
| 10 | <https://arxiv.org/abs/1311.7681v1> | Cobar tensor free algebra and curved extension of the framework. |

Each record was verified from the arXiv primary metadata/PDF header, downloaded, and read at the concrete pages listed in `CodexAIGC.related_reading_notes.zh-CN.md` or the target page audit.

## Exclusion and stopping decisions

- Results about Hopf/Drinfeld coproducts, quantum groups, `C*`-algebra free products, or commutative DG algebras were excluded when their “coproduct” was not the categorical coproduct of associative DG algebras relevant here.
- Search hits that were reviews, index pages, or secondary summaries were not used as bibliographic authority.
- Later arXiv versions were used only when they were the verified current version of a selected paper (de Graaf v2, Keller v3, Poonen v2); the target remained exactly v1.
- The journal publication of the target was not counted as a second paper. It remains a useful future comparison source for detecting post-v1 changes.
- Additional recent classifications of higher-dimensional nilpotent commutative algebras were left out because the 10-paper cap was reached and they are less direct than the selected 2D/3D and arbitrary-field sources.
- An exact nonunital commutative low-dimensional classification remains a literature gap in this first batch. Poonen covers the unital commutative moduli problem; de Graaf covers nonunital associative nilpotent algebras. This gap is explicitly recorded rather than filled by inference.

## Flow counts

- Canonical papers included in database: 10.
- Successful PDF downloads: 10.
- Target source downloads: 1 compressed source + 1 decompressed TeX copy.
- Read with concrete page/section notes: 10.
- Download failures: 0.
- Still queued in the 10-paper database: 0.
- Stop reason: the delegated maximum of 10 read papers was reached; discovery was not exhausted globally.

## Session 002 continuation: rank-one Calabi--Yau source check

The long-term corpus subsequently continued beyond the first-pass cap.  To
audit Remark 6.3, the exact query
`DG polynomial algebra odd generators Calabi-Yau arXiv 1711.01156` was checked
against the official primary record:

- abstract/metadata: <https://arxiv.org/abs/1711.01156v1>;
- PDF: <https://arxiv.org/pdf/1711.01156v1>.

The v1 PDF was downloaded successfully and has SHA-256
`252CFEE6CDF2DBC35E48F89D649837F50D3C6C138EE95B25D3549A87C317F32F`.
The current use is deliberately targeted: metadata and the graded-opposite
convention, PDF page 16 Theorem 6.4, and page 19's proof conclusion and
Corollary 6.5 were checked.  The item is therefore recorded as
`already_downloaded`, not `already_read`; a full 20-page audit remains queued.

Current cumulative corpus counts are 14 records, 14 successful downloads,
13 read records, one targeted-only downloaded record, and zero failures.

## Session 003 continuation: arXiv:1711.01156v1 full audit

- Audit date: 2026-08-26 (Asia/Shanghai).
- Primary record rechecked: <https://arxiv.org/abs/1711.01156v1>.
- Comparison record rechecked: <https://arxiv.org/abs/1805.02001v1>.
- Local target PDF: 20 pages, 253,208 bytes, SHA-256
  `252CFEE6CDF2DBC35E48F89D649837F50D3C6C138EE95B25D3549A87C317F32F`.
- Coverage: PDF text read 20/20 physical pages. Formula-dense pages 2–19 were
  rendered and visually checked against the extracted layout; pages 1 and 20
  are narrative/reference pages and were checked directly in the PDF/layout.

This session supersedes the earlier targeted-only status. The differential
classification and GL-orbit isomorphism theorem were independently recomputed.
The central correction is that the nontrivial normal form has

```text
H(A) = k[x_2,...,x_n]^(2),
```

the second Veronese subring, not a free polynomial algebra on all quadratic
monomials when `n>=3`. The explicit `n=3` relation is
`[x_2^2][x_3^2]=[x_2x_3]^2`. This invalidates the polynomial/global-dimension
step in Proposition 5.1/Theorem 5.2 and the application of Theorem 6.2 in
Corollary 6.3. Formality survives; homological smoothness does not survive for
nontrivial `n>=3`, and the all-Gorenstein claim fails at least for even `n>=4`.

### Exact citation relation to arXiv:1805.02001v1

The comparison paper cites this item as `[MGYC]` on physical pages 1–2 and in
its bibliography on page 29. Its page 2 positively summarizes both the
nontrivial and trivial Calabi--Yau claims. Separately, its page 24 Proposition
6.2 and Remark 6.3 assert that every trivial DG free algebra is non-Gorenstein
and non-Calabi--Yau. At rank one, `k<x>=k[x]`, so 1711.01156 Corollary 6.5 and
1805.02001 Proposition 6.2/Remark 6.3 make opposite statements about the same
DG algebra. Independent `RHom` computation supports the former rank-one
0-Calabi--Yau conclusion. There is no `[MGYC]` marker adjacent to Remark 6.3;
the relation is a document-level logical contradiction, not a local citation.

### Reference-list scan and one addition

Only one new paper was added (well below the maximum of five), because it is a
direct foundational reference and its printed metadata contains several errors:

- Official record: Victor Ginzburg, *Calabi-Yau algebras*,
  <https://arxiv.org/abs/math/0612139v3>.
- PDF: <https://arxiv.org/pdf/math/0612139v3>.
- Local file: `CodexAIGC.papers/CodexAIGC.math.0612139v3.pdf`.
- File size: 1,024,879 bytes.
- SHA-256:
  `EF22F5B752597AB08A4073B65B56DA459C601842EA98AD1A217369C9CD5C5BFF`.
- Status: downloaded and official metadata verified, not full-text read.

The target bibliography writes “V. Ginzberg, Calabi-Yau algebra, arxiv:
math.AG/0612.139 v3”; the official author/title/identifier are Ginzburg,
*Calabi-Yau algebras*, `math/0612139v3`. Other references were not added merely
to increase corpus size.

### Queries issued in this continuation

1. `site:arxiv.org/abs/1711.01156 "DG polynomial algebras and their homological properties"`
2. `site:arxiv.org/abs/1805.02001 "Isomorphism Problem and Homological Properties of DG Free Algebras"`
3. `site:arxiv.org/abs/math/0612139 "Calabi-Yau algebras" Ginzburg`
4. `Veronese subring Gorenstein canonical module` and source-domain variants

The Veronese queries were used as a cross-check only; the audit's counterexample
does not depend on a search snippet. It follows directly from the displayed
relation and Hilbert-function mismatch. Current cumulative counts are 15
records, 15 successful downloads, 14 full-read records, one metadata-verified
downloaded-only reference, and zero download failures.

## Session 004 targeted continuation: free-product cancellation

- Search date: 2026-08-26 (Asia/Shanghai).
- Query cluster: `free product cancellation associative algebras theorem`,
  `"Cancellation conjecture for free associative algebras" Drensky Yu`, and
  `site:arxiv.org "free product" cancellation associative algebras`.
- Verified primary record: Vesselin Drensky and Jie-Tai Yu,
  *Cancellation conjecture for free associative algebras*,
  <https://arxiv.org/abs/math/0606517v1>, submitted 2006-06-21.
- Journal metadata independently matched at DOI
  <https://doi.org/10.1090/S0002-9939-08-09111-9>:
  *Proceedings of the American Mathematical Society* 136 (2008), 3391--3394.
- Local PDF: `CodexAIGC.papers/CodexAIGC.math.0606517v1.pdf`, four pages,
  99,741 bytes, SHA-256
  `46F264F446B7C0E7CD681EE446A15A198F7B9E504D12AA5B63F0FA6FF0113F98`.
- Coverage: 4/4 pages read; per-page notes are in
  `CodexAIGC.math.0606517v1.page_by_page.zh-CN.md`.

Theorem 1.3 proves only the underlying, ungraded rank-two statement

```text
R * K[z] ~= K<x,y>  =>  R ~= K[x].
```

Its centralizer/retraction proof does not control a differential or nonlinear
graded triangular changes of generators, so it is recorded as an adjacent
precedent for Q002, not as evidence that weighted DG cancellation is solved.
The cumulative corpus now has 16 records, 16 downloads, 15 read records, one
downloaded-only record, and zero failures.

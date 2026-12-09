# Primary-source citations for the binary-cubic boundary

Only author papers/preprints and their arXiv source files are used below. Page
numbers refer to the locally archived PDF version named in each entry.

1. J. E. Cremona, *On the equivalence of binary cubic forms*,
   [arXiv:2212.02120v4](https://arxiv.org/abs/2212.02120v4), 14 pages,
   revised 2026-07-07. Relevant locations: p. 2 (main equivalence theorem and
   characteristic hypothesis), p. 4 (twisted action, discriminant/Hessian/cubic
   covariance and resultant), pp. 11--12 (automorphisms), especially Theorem
   18 on p. 12. The archived v1 is used only for the separate version audit.

2. Manjul Bhargava, Arul Shankar, Jacob Tsimerman, *On the
   Davenport--Heilbronn theorems and second order terms*,
   [arXiv:1005.0672v3](https://arxiv.org/abs/1005.0672v3), 38 pages,
   revised 2012-06-20. Relevant locations: pp. 4--6, Theorem 9 and formulas
   (9)--(11) for the twisted Delone--Faddeev correspondence, Proposition 10
   for discriminants, Proposition 12 for stabilizers, and the explicit
   base-ring extension immediately after Proposition 12.

3. András C. Lőrincz, Claudiu Raicu, Jerzy Weyman, *Equivariant D-modules
   on binary cubic forms*,
   [arXiv:1712.09932v1](https://arxiv.org/abs/1712.09932v1), 30 pages,
   submitted 2017-12-28. Relevant locations: p. 1 for the four natural
   `GL_2(C)` orbits and their closures; p. 14 for representatives and natural
   `GL_2` stabilizers. We use its orbit geometry, but recompute stabilizers for
   our diagonal `GL_2 x G_m` action.

4. Manjul Bhargava, Noam Elkies, Ari Shnidman, *The average size of the
   3-isogeny Selmer groups of elliptic curves `y^2=x^3+k`*,
   [arXiv:1610.05759v1](https://arxiv.org/abs/1610.05759v1), 25 pages,
   submitted 2016-10-18. Relevant locations: pp. 7--11 for fixed-discriminant
   binary cubics, their Hessian/Jacobian covariants, and the classical syzygy;
   p. 11 explicitly traces the identities to Hilbert and Schur while also
   giving directly checkable formulas.

5. Stanley Yao Xiao, *On binary cubic and quartic forms*,
   [arXiv:1610.09208v2](https://arxiv.org/abs/1610.09208v2), 14 pages,
   revised 2018-01-23. Relevant locations: p. 3 for the projective
   automorphism group of three distinct geometric roots; pp. 6--7, Theorem
   3.1, for rational automorphism groups.

6. Rajesh S. Kulkarni, Charlotte Ure, *A moduli interpretation of untwisted
   binary cubic forms*,
   [arXiv:2103.16691v1](https://arxiv.org/abs/2103.16691v1), 25 pages,
   submitted 2021-03-30. Relevant locations: p. 1 and pp. 15--16. This is a
   boundary/exclusion source: its natural untwisted `GL_2` quotient has a
   richer elliptic/Brauer moduli interpretation and is not the quotient used
   in the present theorem.

## Action-convention crosswalk

The present group is

\[
(g,s)\cdot T=s g^{\otimes 3}T,
\qquad G=\operatorname{GL}_2\times\mathbb G_m.
\]

In every characteristic, define the twisted tensor action on the actual
rank-zero representation by

\[
M\star_\Gamma T=\det(M)^{-1}M^{\otimes3}T,
\qquad T\in\Gamma^3(V).
\]

The two tensor actions are related by the split epimorphism

\[
\Phi(g,s)=s\det(g)g,
\qquad \ker\Phi=\{(tI_2,t^{-3})\}.
\]

Consequently `Gamma^3(V)/G` and the twisted-tensor `GL_2` quotient of
`Gamma^3(V)` have the same orbits in every characteristic, and each twisted
tensor stabilizer acquires one central `G_m` factor.

Only when `char(k) != 3` does the equivariant isomorphism
`Gamma^3(V) -> Sym^3(V)` identify this with the literature's binary-cubic
action

\[
M\star f=\det(M)^{-1}\operatorname{Sym}^3(M)f.
\]

In characteristic 3 no equality with the ordinary binary-cubic quotient is
asserted. No source using `SL_2` alone, untwisted `GL_2` alone, or `GL_2^3`
is cited as if it computed our stabilizer.

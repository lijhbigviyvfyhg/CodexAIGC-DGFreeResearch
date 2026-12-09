# Independent exhaustive classification over \(\mathbf F_2\), weights \((1,1,2)\)

This directory contains a self-contained exhaustive computation for the connected unital tensor algebra

\[
A=T_{\mathbf F_2}(x,y,z),\qquad |x|=|y|=1,\quad |z|=2,
\]

with a degree-\(+1\) differential. No code from the other DG-free-algebra experiments is imported.

## Exact scope and conventions

- \(d(x),d(y)\in A^2\) and \(d(z)\in A^3\) are unrestricted before imposing \(d^2=0\).
- In characteristic two, the graded Leibniz sign is always \(+1\).
- It is enough to test \(d^2\) on \(x,y,z\), because \(d^2\) is a degree-two derivation.
- DG isomorphisms are degree-zero unital graded-algebra isomorphisms.
- The degree-two and degree-three bases are

  \[
  A^2=(xx,xy,yx,yy,z),
  \]

  \[
  A^3=(xxx,xxy,xyx,xyy,yxx,yxy,yyx,yyy,xz,yz,zx,zy).
  \]

Thus there are \(2^{5+5+12}=2^{22}=4,194,304\) candidate generator assignments.

Every graded automorphism has the unique form

\[
\phi(x,y)=M(x,y),\qquad \phi(z)=z+t(x,y),
\]

where \(M\in GL(2,2)\) and \(t\in\langle xx,xy,yx,yy\rangle\). Hence the full group has order \(6\cdot16=96\). With left-after-right composition, the implemented law is

\[
(M,t)(N,s)=(MN,t+\rho(M)s),
\]

and it acts on differentials by \(d\mapsto\phi d\phi^{-1}\).

## Exact result

- Valid differentials: **1,096**.
- Minimal differentials: **1,000**.
- Nonminimal differentials: **96**.
- DG-isomorphism classes: **80**.
- Minimal DG-isomorphism classes: **78**.
- Nonminimal DG-isomorphism classes: **2**.

Here “minimal” means \(d(V)\subset T^{\ge2}(V)\). In this weight pattern it is equivalent to the induced indecomposable differential having rank zero; rank one is the only other possibility.

The two nonminimal classes have canonical representatives

\[
(dx,dy,dz)=(z,0,0),
\qquad
(dx,dy,dz)=(z,yy,0).
\]

Both have orbit size \(48\) and stabilizer order \(2\). Their computed \((\dim H^0,\ldots,\dim H^4)\) are respectively \((1,1,1,1,1)\) and \((1,0,0,0,0)\).

## Verification performed

- Weighted word dimensions \((1,2,5,12,29,70,169)\) in degrees \(0\) through \(6\), satisfying \(a_n=2a_{n-1}+a_{n-2}\).
- A pruned exhaustive enumerator was compared with a literal full \(2^{22}\)-candidate scan.
- The generator equations occupy exactly \(12+12+29=53\) word-coefficient slots; their explicit formulas are recorded in `CodexAIGC.coefficient_equations.md`.
- A separate sparse-word/symmetric-difference implementation checked \(d^2=0\) for all 1,096 accepted assignments and for 25,002 deterministic sample points in the full universe.
- For every accepted assignment, \(d^2\) was also checked on every weighted-word basis element in degrees zero through four (53,704 checks, landing through \(A^6\)).
- All \(96^2\) group products and all \(96^3\) associativity triples were checked.
- Compiled conjugation was compared against direct \(\phi d\phi^{-1}\), including composition-direction tests.
- The valid set was checked under all \(1,096\times96\) group actions.
- Orbit-stabilizer was checked class by class.
- Burnside gives fixed-point sum \(7,680\), hence \(7,680/96=80\) orbits.
- Low-degree cohomology dimensions were computed from the ranks of \(d:A^n\to A^{n+1}\) for \(0\le n\le4\).

## Files

- `CodexAIGC.enumerate_f2_112.py`: independent enumerator and all self-tests.
- `CodexAIGC.coefficient_equations.md`: the complete 53-equation coordinate form of \(d^2=0\).
- `CodexAIGC.representatives.jsonl`: one complete machine-readable record per isomorphism class, including canonical differential, orbit size, full stabilizer-ID list, and \(H^0\) through \(H^4\).
- `CodexAIGC.automorphism_group.json`: all 96 automorphisms, inverses, the complete composition table, and action conventions.
- `CodexAIGC.orbit_summary.csv`: compact human-readable table of the 80 representatives.
- `CodexAIGC.summary.json`: exact aggregate counts, layer histograms, Burnside data, self-test counts, and stable code hashes.
- `CodexAIGC.manifest.json`: SHA-256 hashes of the reproducibility artifacts.

Run with:

```powershell
python .\CodexAIGC.enumerate_f2_112.py
```

The canonical code packs the five \(dx\) bits, five \(dy\) bits, and twelve \(dz\) bits into positions \(0\ldots21\), in the displayed basis order.

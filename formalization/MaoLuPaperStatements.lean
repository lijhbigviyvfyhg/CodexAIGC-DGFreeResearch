import MaoLu41.PaperInterface
import MaoLuCompact.CalabiYau
import MaoLuDerivedTensor.DerivedPicard
import MaoLuDerivedObstruction.PaperCounterexample
import MaoLuInvariants.Koszul

/-! Statement formalization of Mao–Lu, arXiv:2508.17574v1. Each definition names a
proposition in the paper's field context. -/

namespace MaoLuPaperStatements

open DGAlgebra MaoLuDG MaoLuExt

/-- Proposition 2.1. The presentation is `k[z,c]/(z²)` with degrees 1 and 2,
where the generators map to `[x₃]` and `[x₁ x₃ + x₃ x₁]`. -/
def proposition2_1 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : Prop :=
  ∃ e : PaperCohomologyPresentation k ≃ₐ[k] CohomologyRing (data1 k),
    e (presentationZ k) = zClass (generators1 k) ∧
    e (presentationC k) = cClass (generators1 k) ∧
    ∀ n (x : PaperCohomologyPresentation k),
      x ∈ presentationDegree k n ↔ e x ∈ cohomologyDegree (data1 k) n

/-- The derived Picard group calculation in Proposition 2.2. -/
def dpicCalculation1 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : Prop :=
  Nonempty (MaoLuDerivedTensor.DPic (dgAlgebra (data1 k)) ≃*
    (Multiplicative ℤ × MaoLu41.matrixSubgroup1 (k := k)))

/-- Proposition 2.2. A finite minimal semi-free resolution with degree-zero
generators witnesses Koszulness. The Calabi–Yau condition includes smoothness. -/
def proposition2_2 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : Prop :=
  Nonempty (MaoLuInvariants.FiniteKoszulResolution (data1 k)) ∧
    MaoLuCompact.ZeroCalabiYau (dgAlgebra (data1 k)) ∧
    dpicCalculation1 k

/-- Proposition 3.1. The same weighted presentation has generators mapping
to `[y₃]` and `[y₁² + y₂ y₃ + y₃ y₂]`. -/
def proposition3_1 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : Prop :=
  ∃ e : PaperCohomologyPresentation k ≃ₐ[k] CohomologyRing (data2 k),
    e (presentationZ k) = zClass (generators2 k) ∧
    e (presentationC k) = cClass (generators2 k) ∧
    ∀ n (x : PaperCohomologyPresentation k),
      x ∈ presentationDegree k n ↔ e x ∈ cohomologyDegree (data2 k) n

/-- The derived Picard group calculation in Proposition 3.2. -/
def dpicCalculation2 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : Prop :=
  Nonempty (MaoLuDerivedTensor.DPic (dgAlgebra (data2 k)) ≃*
    (Multiplicative ℤ × MaoLu41.matrixSubgroup2 (k := k)))

/-- Proposition 3.2. The second DG algebra is Koszul and zero-Calabi–Yau,
and its derived Picard group is the second matrix-group product. -/
def proposition3_2 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : Prop :=
  Nonempty (MaoLuInvariants.FiniteKoszulResolution (data2 k)) ∧
    MaoLuCompact.ZeroCalabiYau (dgAlgebra (data2 k)) ∧
    dpicCalculation2 k

/-- Proposition 4.1. The two derived Picard groups are nonisomorphic. -/
def proposition4_1 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : Prop :=
  ¬ Nonempty (MaoLuDerivedTensor.DPic (dgAlgebra (data1 k)) ≃*
    MaoLuDerivedTensor.DPic (dgAlgebra (data2 k)))

/-- The main counterexample. The underlying graded components, product and unit
agree. The cohomology rings are graded-isomorphic, and the derived categories
admit no additive equivalence that commutes coherently with integer shifts. -/
def mainCounterexample (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : Prop :=
  (∀ q : ℤ, (dgAlgebra (data1 k)).X.X q = (dgAlgebra (data2 k)).X.X q) ∧
    (∀ (i j q : ℤ) (h : i + j = q),
      (algebraProduct (data1 k)).component i j q h =
        (algebraProduct (data2 k)).component i j q h) ∧
    (algebraUnitComponent (dgAlgebra (data1 k)) =
      algebraUnitComponent (dgAlgebra (data2 k))) ∧
    (∃ e : CohomologyRing (data1 k) ≃ₐ[k] CohomologyRing (data2 k),
      ∀ (n : ℕ) (x : CohomologyRing (data1 k)),
        x ∈ cohomologyDegree (data1 k) n ↔ e x ∈ cohomologyDegree (data2 k) n) ∧
    ¬ MaoLuDerivedObstruction.AdditiveShiftDerivedEquivalent k

end MaoLuPaperStatements

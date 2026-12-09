import DGAlgebra.ModuleTranslation
import DGAlgebra.ModuleLinear
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-! Shifting an A-linear Hom complex and computing its cohomology by shifted homotopy maps. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleHomRightShiftLinearEquiv (M N : LeftModule A) (n q : ℤ) :
    aLinearCochains M N (q + n) ≃ₗ[R] aLinearCochains M (shiftModule N n) q where
  toFun f := ⟨f.val.rightShift n q rfl, (isALinear_rightShift_iff _ n q rfl).2 f.property⟩
  invFun f := ⟨f.val.rightUnshift (q + n) rfl, by
    apply (isALinear_rightShift_iff _ n q rfl).1
    rw [Cochain.rightShift_rightUnshift]
    exact f.property⟩
  left_inv f := by
    apply Subtype.ext
    exact Cochain.rightUnshift_rightShift f.val n q rfl
  right_inv f := by
    apply Subtype.ext
    exact Cochain.rightShift_rightUnshift f.val (q + n) rfl
  map_add' f g := by
    apply Subtype.ext
    exact Cochain.rightShift_add f.val g.val n q rfl
  map_smul' r f := by
    apply Subtype.ext
    exact Cochain.rightShift_smul f.val n q rfl r

@[simp]
theorem moduleHomRightShiftLinearEquiv_apply_val (M N : LeftModule A) (n q : ℤ)
    (f : aLinearCochains M N (q + n)) :
    (moduleHomRightShiftLinearEquiv M N n q f).val = f.val.rightShift n q rfl := rfl

def moduleHomRightShiftIso (M N : LeftModule A) (n : ℤ) :
    (moduleHomComplex M N)⟦n⟧ ≅ moduleHomComplex M (shiftModule N n) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun q => (moduleHomRightShiftLinearEquiv M N n q).toModuleIso) ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change δ i (i + 1) (f.val.rightShift n i rfl) =
    (n.negOnePow • δ (i + n) (i + 1 + n) f.val).rightShift n (i + 1) rfl
  rw [Cochain.δ_rightShift _ n i (i + 1) rfl (i + 1 + n) rfl,
    Cochain.rightShift_units_smul]

def moduleHomCohomologyEquivShiftedHom (M N : LeftModule A) (n : ℤ) :
    ((moduleHomComplex M N).homology n) ≃ₗ[R]
      ((toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj (shiftModule N n)) :=
  (((Functor.shiftIso
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0)
      n 0 n (add_zero n)).app (moduleHomComplex M N)).symm.toLinearEquiv).trans
    (((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).mapIso
      (moduleHomRightShiftIso M N n)).toLinearEquiv.trans
        (nativeModuleZeroCohomologyLinearEquivHomotopy M (shiftModule N n)))

end DGAlgebra

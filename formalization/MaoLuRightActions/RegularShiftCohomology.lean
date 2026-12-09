import MaoLuRightActions.CohomologyScalars
import MaoLuTensorShift.NormalFormShift
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

namespace MaoLuRightActions
open CategoryTheory CategoryTheory.Limits HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuExactModels
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Nontrivial S] [Algebra k S]
local instance regularShiftCohomologyCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

def actualCohomologyIso {K L : CochainComplex (ModuleCat.{0} S) ℤ}
    (e : (DerivedCategory.Q (C := ModuleCat S)).obj K≅(DerivedCategory.Q (C := ModuleCat S)).obj L) (q : ℤ) :
    K.homology q≅L.homology q :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat S) q).symm.app K≪≫
    (DerivedCategory.homologyFunctor (ModuleCat S) q).mapIso e≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat S) q).app L

theorem single_cohomology_zero (p q : ℤ) (hq : q≠p) :
    IsZero (((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S)).homology q) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_single_obj_X (ComplexShape.up ℤ) p (ModuleCat.of S S) q hq)

def regularShift_ordinary_single (M : LeftModule (constantAlgebra (R := k) S)) (p : ℤ)
    (e : (toDerived (constantAlgebra S)).obj M≅
      (((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦-p⟧)) :
    (DerivedCategory.Q (C := ModuleCat S)).obj (ordinaryComplex M)≅
      (DerivedCategory.Q (C := ModuleCat S)).obj
        ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S)) :=
  (ordinaryDerivedEquivalenceFactors.app M).symm≪≫ordinaryDerivedEquivalence.functor.mapIso e≪≫
    MaoLuTensorShift.ordinaryShiftedRegularIso p

def regularShift_cohomologyIso (M : LeftModule (constantAlgebra (R := k) S)) (p : ℤ)
    (e : (toDerived (constantAlgebra S)).obj M≅
      (((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦-p⟧)) :
    (ordinaryComplex M).homology p≅ModuleCat.of S S :=
  actualCohomologyIso (regularShift_ordinary_single M p e) p≪≫
    (HomologicalComplex.homologyFunctorSingleIso (ModuleCat S) (ComplexShape.up ℤ) p).app (ModuleCat.of S S)

theorem regularShift_cohomology_concentrated (M : LeftModule (constantAlgebra (R := k) S)) (p : ℤ)
    (e : (toDerived (constantAlgebra S)).obj M≅
      (((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦-p⟧))
    (q : ℤ) (hq : q≠p) : IsZero ((ordinaryComplex M).homology q) :=
  (actualCohomologyIso (regularShift_ordinary_single M p e) q).isZero_iff.mpr (single_cohomology_zero p q hq)

def regularShift_rightAlgEnd (P : Bimod (constantAlgebra (R := k) S) (constantAlgebra S)) (p : ℤ)
    (e : (toDerived (constantAlgebra S)).obj ((forgetRightAction _ _).obj P)≅
      (((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦-p⟧)) : S→ₐ[k]S :=
  rightCohomologyAlgEnd P p (regularShift_cohomologyIso ((forgetRightAction _ _).obj P) p e).toLinearEquiv

end
end MaoLuRightActions

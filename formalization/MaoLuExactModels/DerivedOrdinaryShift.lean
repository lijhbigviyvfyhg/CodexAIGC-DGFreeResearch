import MaoLuExactModels.OrdinaryCommShift
import Mathlib.CategoryTheory.Shift.Adjunction

namespace MaoLuExactModels
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance ordinaryShiftDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

instance ordinaryDerivedInput_commShift : (ordinaryDerivedInput (R := R) (S := S)).CommShift ℤ :=
  inferInstanceAs ((toOrdinary ⋙ DerivedCategory.Q (C := ModuleCat S)).CommShift ℤ)

def ordinaryDerivedLifting : Localization.Lifting (toDerived (constantAlgebra (R := R) S))
    (quasiIsomorphisms (constantAlgebra S)) ordinaryDerivedInput ordinaryDerivedEquivalence.functor :=
  ⟨ordinaryDerivedEquivalenceFactors⟩

instance ordinaryDerivedEquivalence_commShift :
    (ordinaryDerivedEquivalence (R := R) (S := S)).functor.CommShift ℤ := by
  letI := ordinaryDerivedLifting (R := R) (S := S)
  exact Functor.commShiftOfLocalization (toDerived (constantAlgebra S))
    (quasiIsomorphisms (constantAlgebra S)) ℤ ordinaryDerivedInput ordinaryDerivedEquivalence.functor

instance ordinaryDerivedFactors_commShift :
    NatTrans.CommShift (ordinaryDerivedEquivalenceFactors (R := R) (S := S)).hom ℤ := by
  letI := ordinaryDerivedLifting (R := R) (S := S)
  exact NatTrans.commShift_iso_hom_of_localization (toDerived (constantAlgebra S))
    (quasiIsomorphisms (constantAlgebra S)) ℤ ordinaryDerivedInput ordinaryDerivedEquivalence.functor

instance ordinaryDerivedInverse_commShift :
    (ordinaryDerivedEquivalence (R := R) (S := S)).inverse.CommShift ℤ :=
  ordinaryDerivedEquivalence.commShiftInverse ℤ

instance ordinaryDerivedEquivalence_shift : (ordinaryDerivedEquivalence (R := R) (S := S)).CommShift ℤ :=
  ordinaryDerivedEquivalence.commShift_of_functor ℤ

instance ordinaryDerivedEquivalence_additive :
    (ordinaryDerivedEquivalence (R := R) (S := S)).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

instance ordinaryDerivedInverse_additive :
    (ordinaryDerivedEquivalence (R := R) (S := S)).inverse.Additive := by
  let E := ordinaryDerivedEquivalence (R := R) (S := S)
  letI : (E.inverse ⋙ E.functor).Additive := Functor.additive_of_iso E.counitIso.symm
  exact Functor.additive_of_comp_faithful E.inverse E.functor

end
end MaoLuExactModels

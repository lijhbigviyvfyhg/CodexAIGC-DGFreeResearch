import MaoLuExactModels.DerivedOrdinaryShift
import MaoLuDGSupport.SignCommShift
import Mathlib.CategoryTheory.Shift.Quotient

namespace MaoLuFiniteCells
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuExactModels
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance signedInputDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

/-- The actual ordinary-complex functor, with its exact signed shift comparison. -/
def signedOrdinary : LeftModule (constantAlgebra (R := R) S)⥤CochainComplex (ModuleCat.{0} S) ℤ :=
  toOrdinary

instance signedOrdinary_additive : (signedOrdinary (R := R) (S := S)).Additive := by
  change (toOrdinary (R := R) (S := S)).Additive
  exact Functor.additive_of_preserves_binary_products _

instance signedOrdinary_commShift : (signedOrdinary (R := R) (S := S)).CommShift ℤ :=
  signTwistCommShift (toOrdinary (R := R) (S := S))

def signedOrdinaryInput : LeftModule (constantAlgebra (R := R) S)⥤DerivedCategory (ModuleCat.{0} S) :=
  signedOrdinary⋙DerivedCategory.Q

instance signedOrdinaryInput_additive : (signedOrdinaryInput (R := R) (S := S)).Additive :=
  inferInstanceAs ((signedOrdinary (R := R) (S := S)⋙DerivedCategory.Q).Additive)

instance signedOrdinaryInput_commShift : (signedOrdinaryInput (R := R) (S := S)).CommShift ℤ :=
  inferInstanceAs ((signedOrdinary (R := R) (S := S)⋙DerivedCategory.Q).CommShift ℤ)

theorem signedOrdinaryInput_homotopic {M N : LeftModule (constantAlgebra (R := R) S)}
    {f g : M⟶N} (h : ModuleHomotopic f g) :
    (signedOrdinaryInput (R := R) (S := S)).map f=signedOrdinaryInput.map g :=
  h.map_eq_of_inverts_cylinder signedOrdinaryInput
    (fun M => ordinaryDerivedInput_inverts (moduleCylinderπ M) (moduleCylinderπ_quasiIso M))

def homotopyOrdinaryInput : ModuleHomotopyCategory (constantAlgebra (R := R) S)⥤
    DerivedCategory (ModuleCat.{0} S) :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation (constantAlgebra S)) signedOrdinaryInput
    (fun _ _ _ _ h => signedOrdinaryInput_homotopic h)

def homotopyOrdinaryInputFactors : toModuleHomotopy (constantAlgebra (R := R) S)⋙
    homotopyOrdinaryInput≅signedOrdinaryInput := CategoryTheory.Quotient.lift.isLift _ _ _

instance homotopyOrdinaryInput_commShift : (homotopyOrdinaryInput (R := R) (S := S)).CommShift ℤ :=
  CategoryTheory.Quotient.liftCommShift _ _ _ _

instance homotopyOrdinaryInputFactors_commShift :
    NatTrans.CommShift (homotopyOrdinaryInputFactors (R := R) (S := S)).hom ℤ :=
  CategoryTheory.Quotient.liftCommShift_compatibility _ _ _ _

instance homotopyOrdinaryInput_additive : (homotopyOrdinaryInput (R := R) (S := S)).Additive where
  map_add := by
    rintro ⟨M⟩ ⟨N⟩ f g
    obtain ⟨f,rfl⟩ := (toModuleHomotopy (constantAlgebra (R := R) S)).map_surjective f
    obtain ⟨g,rfl⟩ := (toModuleHomotopy (constantAlgebra (R := R) S)).map_surjective g
    rw [←Functor.map_add]
    change signedOrdinaryInput.map (f+g)=signedOrdinaryInput.map f+signedOrdinaryInput.map g
    exact Functor.map_add _

end
end MaoLuFiniteCells

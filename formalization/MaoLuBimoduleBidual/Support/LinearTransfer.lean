import MaoLuDGSupport.AdjunctionLinear
import Mathlib.Algebra.Module.TransferInstance

universe u₁ u₂ v₁ v₂ w
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]
  (R : Type w) [Ring R] [Linear R D] (F : C ⥤ D) (hF : F.FullyFaithful) [F.Additive]

def fullyFaithfulHomAddEquiv (X Y : C) : (X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y) :=
  { hF.homEquiv with map_add' := fun f g => F.map_add (f := f) (g := g) }

def linearOfFullyFaithful : Linear R C where
  homModule X Y := (fullyFaithfulHomAddEquiv F hF X Y).module R
  smul_comp X Y Z r f g := by
    apply hF.map_injective
    change F.map (hF.preimage (r • F.map f) ≫ g) =
      F.map (hF.preimage (r • F.map (f ≫ g)))
    rw [F.map_comp, hF.map_preimage, hF.map_preimage, F.map_comp, Linear.smul_comp]
  comp_smul X Y Z f r g := by
    apply hF.map_injective
    change F.map (f ≫ hF.preimage (r • F.map g)) =
      F.map (hF.preimage (r • F.map (f ≫ g)))
    rw [F.map_comp, hF.map_preimage, hF.map_preimage, F.map_comp, Linear.comp_smul]

theorem linearOfFullyFaithful_functor_linear :
    letI := linearOfFullyFaithful R F hF
    F.Linear R := by
  letI := linearOfFullyFaithful R F hF
  refine ⟨?_⟩
  intro X Y f r
  exact hF.homEquiv.apply_symm_apply _

def fullyFaithfulHomLinearEquiv [Linear R C] [F.Linear R] (X Y : C) :
    (X ⟶ Y) ≃ₗ[R] (F.obj X ⟶ F.obj Y) :=
  { hF.homEquiv with
    map_add' := fun f g => F.map_add (f := f) (g := g)
    map_smul' := fun r f => F.map_smul r f }

end DGAlgebra

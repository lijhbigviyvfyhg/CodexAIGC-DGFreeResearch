import MaoLuDGSupport.RightModuleOpposite
import DGAlgebra.ModuleHomotopy

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def RightModuleHomotopic {M N : RightModule A} (f g : M ⟶ N) : Prop :=
  ModuleHomotopic ((rightModuleToOpposite A).map f) ((rightModuleToOpposite A).map g)

theorem rightModuleInverse_homotopic {M N : LeftModule (oppositeAlgebra A)} {f g : M ⟶ N}
    (h : ModuleHomotopic f g) :
    RightModuleHomotopic ((rightModuleOppositeEquivalence A).inverse.map f)
      ((rightModuleOppositeEquivalence A).inverse.map g) := by
  let E := rightModuleOppositeEquivalence A
  have h' := (ModuleHomotopic.compLeft (E.counitIso.hom.app M) h).compRight
    (E.counitIso.inv.app N)
  have hf : E.functor.map (E.inverse.map f) =
      (E.counitIso.hom.app M ≫ f) ≫ E.counitIso.inv.app N :=
    (E.counitIso.app N).eq_comp_inv.2 (E.counitIso.hom.naturality f)
  have hg : E.functor.map (E.inverse.map g) =
      (E.counitIso.hom.app M ≫ g) ≫ E.counitIso.inv.app N :=
    (E.counitIso.app N).eq_comp_inv.2 (E.counitIso.hom.naturality g)
  rw [← hf, ← hg] at h'
  exact h'

end DGAlgebra

import DGAlgebra.ModuleTelescope
import MaoLuDGSupport.ModuleInjectiveProduct

universe u
open CategoryTheory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {S : Type u}
  (M : S → LeftModule A)

theorem moduleCoproduct_homotopic {N : LeftModule A} (f g : moduleCoproduct M ⟶ N)
    (hf : ∀ s, ModuleHomotopic (moduleCoproductι M s ≫ f) (moduleCoproductι M s ≫ g)) :
    ModuleHomotopic f g := by
  apply (moduleHomotopic_sub_zero_iff _ _).1
  apply moduleCoproduct_homotopic_zero
  intro s
  simpa only [Preadditive.comp_sub] using (moduleHomotopic_sub_zero_iff _ _).2 (hf s)

def homotopyModuleCoproductCofan : Cofan (fun s => (toModuleHomotopy A).obj (M s)) :=
  Cofan.mk ((toModuleHomotopy A).obj (moduleCoproduct M))
    (fun s => (toModuleHomotopy A).map (moduleCoproductι M s))

def homotopyModuleCoproductIsColimit : IsColimit (homotopyModuleCoproductCofan M) := by
  refine mkCofanColimit (homotopyModuleCoproductCofan M)
    (fun c => (toModuleHomotopy A).map (moduleCoproductDesc M
      (fun s => (toModuleHomotopy A).preimage (c.inj s)))) ?_ ?_
  · intro c s
    change (toModuleHomotopy A).map (moduleCoproductι M s) ≫ (toModuleHomotopy A).map _ = c.inj s
    rw [← Functor.map_comp, moduleCoproductι_desc, Functor.map_preimage]
  · intro c m hm
    obtain ⟨m, rfl⟩ := (toModuleHomotopy A).map_surjective m
    apply (toModuleHomotopy_map_eq_iff A _ _).2
    apply moduleCoproduct_homotopic
    intro s
    apply (toModuleHomotopy_map_eq_iff A _ _).1
    rw [Functor.map_comp, moduleCoproductι_desc, Functor.map_preimage]
    exact hm s

instance toModuleHomotopy_preservesCoproduct :
    PreservesColimit (Discrete.functor M) (toModuleHomotopy A) :=
  preservesColimit_of_preserves_colimit_cocone (moduleCoproductIsColimit M)
    ((isColimitMapCoconeCofanMkEquiv (toModuleHomotopy A) M (moduleCoproductι M)).symm
      (homotopyModuleCoproductIsColimit M))

instance toModuleHomotopy_preservesCoproductsOfShape :
    PreservesColimitsOfShape (Discrete S) (toModuleHomotopy A) :=
  preservesColimitsOfShape_of_discrete _

instance moduleHomotopy_hasCoproducts : HasCoproducts.{u} (ModuleHomotopyCategory A) :=
  hasCoproducts_of_colimit_cofans
    (fun X => homotopyModuleCoproductCofan (fun s => (X s).as))
    (fun X => homotopyModuleCoproductIsColimit (fun s => (X s).as))

instance moduleHomotopy_hasProducts : HasProducts.{u} (ModuleHomotopyCategory A) :=
  hasProducts_of_limit_fans
    (fun X => homotopyModuleProductFan (fun s => (X s).as))
    (fun X => homotopyModuleProductIsLimit (fun s => (X s).as))

end DGAlgebra

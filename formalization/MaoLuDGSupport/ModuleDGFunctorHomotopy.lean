import MaoLuDGSupport.ModuleDGFunctorLinear
import Mathlib.Algebra.Homology.HomotopyCategory

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A)

theorem homotopic {M N : LeftModule A} {f g : M ⟶ N} (h : ModuleHomotopic f g) :
    Nonempty (Homotopy (F.toFunctor.map f) (F.toFunctor.map g)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨F.map s, ?_⟩⟩
  have hδ : moduleHomDifferential M N (-1) 0 s =
      (strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val := Subtype.ext hs
  rw [F.map_differential' (by decide), hδ]
  have hadd := (F.mapCochain M N 0).map_add
    ((strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val)
    (strictMapToModuleCocycle g).val
  rw [sub_add_cancel] at hadd
  exact (F.map_ofHom f).symm.trans (hadd.trans
    (congrArg (F.map ((strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val) + ·)
      (F.map_ofHom g)))

def toHomotopy : ModuleHomotopyCategory A ⥤ HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation A)
    (F.toFunctor ⋙ HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ))
    (fun _ _ _ _ h => by
      obtain ⟨hh⟩ := F.homotopic h
      exact HomotopyCategory.eq_of_homotopy _ _ hh)

def toHomotopyFactors : toModuleHomotopy A ⋙ F.toHomotopy ≅
    F.toFunctor ⋙ HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift.isLift _ _ _

instance toHomotopy_additive : F.toHomotopy.Additive where
  map_add := by
    rintro ⟨M⟩ ⟨N⟩ f g
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
    obtain ⟨g, rfl⟩ := (toModuleHomotopy A).map_surjective g
    rw [← Functor.map_add]
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
      (F.toFunctor.map (f + g)) = _
    rw [Functor.map_add, Functor.map_add]
    rfl

end DGAlgebra.ModuleDGFunctor

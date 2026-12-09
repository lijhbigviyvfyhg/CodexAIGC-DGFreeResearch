import MaoLuTensorSupport.ModuleDGFunctorHomotopyLinear
import MaoLuTensorSupport.ModuleDGFunctorConeIso
import DGAlgebra.ModuleConeLift

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

structure ModuleDGFunctorToModule (A B : Algebra R) where
  toFunctor : LeftModule A ⥤ LeftModule B
  mapCochain (M N : LeftModule A) (n : ℤ) :
    aLinearCochains M N n →ₗ[R] aLinearCochains (toFunctor.obj M) (toFunctor.obj N) n
  map_ofHom {M N : LeftModule A} (f : M ⟶ N) :
    mapCochain M N 0 (strictMapToModuleCocycle f).val =
      (strictMapToModuleCocycle (toFunctor.map f)).val
  map_comp {M N P : LeftModule A} {n m k : ℤ}
    (f : aLinearCochains M N n) (g : aLinearCochains N P m) (h : n + m = k) :
    mapCochain M P k (moduleCochainComp f g h) =
      moduleCochainComp (mapCochain M N n f) (mapCochain N P m g) h
  map_differential {M N : LeftModule A} {n : ℤ} (f : aLinearCochains M N n) :
    moduleHomDifferential (toFunctor.obj M) (toFunctor.obj N) n (n + 1) (mapCochain M N n f) =
      mapCochain M N (n + 1) (moduleHomDifferential M N n (n + 1) f)

namespace ModuleDGFunctorToModule
variable {A B : Algebra R} (F : ModuleDGFunctorToModule A B)

abbrev map {M N : LeftModule A} {n : ℤ} (f : aLinearCochains M N n) :=
  F.mapCochain M N n f

theorem map_differential' {M N : LeftModule A} {n m : ℤ} (h : n + 1 = m)
    (f : aLinearCochains M N n) :
    moduleHomDifferential (F.toFunctor.obj M) (F.toFunctor.obj N) n m (F.map f) =
      F.map (moduleHomDifferential M N n m f) := by
  subst m
  exact F.map_differential f

def toUnderlying : ModuleDGFunctor A where
  toFunctor := F.toFunctor ⋙ forgetModule B
  mapCochain M N n := (aLinearCochains (F.toFunctor.obj M) (F.toFunctor.obj N) n).subtype.comp
    (F.mapCochain M N n)
  map_ofHom f := congrArg Subtype.val (F.map_ofHom f)
  map_comp f g h := congrArg Subtype.val (F.map_comp f g h)
  map_differential f := congrArg Subtype.val (F.map_differential f)

instance toFunctor_additive : F.toFunctor.Additive where
  map_add := by
    intro M N f g
    apply Mod_.hom_ext
    rw [leftModule_add_hom]
    exact F.toUnderlying.toFunctor.map_add (f := f) (g := g)

instance toFunctor_linear : F.toFunctor.Linear R where
  map_smul f r := by
    apply Mod_.hom_ext
    rw [leftModule_smul_hom]
    exact F.toUnderlying.toFunctor.map_smul r f

theorem homotopic {M N : LeftModule A} {f g : M ⟶ N} (h : ModuleHomotopic f g) :
    ModuleHomotopic (F.toFunctor.map f) (F.toFunctor.map g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨F.map s, ?_⟩
  have hδ : moduleHomDifferential M N (-1) 0 s =
      (strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val := Subtype.ext hs
  have ht : moduleHomDifferential (F.toFunctor.obj M) (F.toFunctor.obj N) (-1) 0 (F.map s) =
      (strictMapToModuleCocycle (F.toFunctor.map f)).val -
        (strictMapToModuleCocycle (F.toFunctor.map g)).val := by
    rw [F.map_differential' (by decide), hδ]
    exact ((F.mapCochain M N 0).map_sub (strictMapToModuleCocycle f).val
      (strictMapToModuleCocycle g).val).trans (congrArg₂ (· - ·) (F.map_ofHom f) (F.map_ofHom g))
  exact congrArg Subtype.val ht

def toHomotopy : ModuleHomotopyCategory A ⥤ ModuleHomotopyCategory B :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation A) (F.toFunctor ⋙ toModuleHomotopy B)
    (fun _ _ _ _ h => (toModuleHomotopy_map_eq_iff B _ _).2 (F.homotopic h))

def toHomotopyFactors : toModuleHomotopy A ⋙ F.toHomotopy ≅ F.toFunctor ⋙ toModuleHomotopy B :=
  CategoryTheory.Quotient.lift.isLift _ _ _

instance toHomotopy_additive : F.toHomotopy.Additive where
  map_add := by
    rintro ⟨M⟩ ⟨N⟩ f g
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
    obtain ⟨g, rfl⟩ := (toModuleHomotopy A).map_surjective g
    rw [← Functor.map_add]
    change (toModuleHomotopy B).map (F.toFunctor.map (f + g)) = _
    rw [Functor.map_add, Functor.map_add]
    rfl

instance toHomotopy_linear : F.toHomotopy.Linear R where
  map_smul := by
    rintro ⟨M⟩ ⟨N⟩ f r
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
    rw [← (toModuleHomotopy A).map_smul]
    change (toModuleHomotopy B).map (F.toFunctor.map (r • f)) = _
    rw [F.toFunctor.map_smul, (toModuleHomotopy B).map_smul]
    rfl

def identity (A : Algebra R) : ModuleDGFunctorToModule A A where
  toFunctor := 𝟭 _
  mapCochain _ _ _ := LinearMap.id
  map_ofHom _ := rfl
  map_comp _ _ _ := rfl
  map_differential _ := rfl

def comp {C : Algebra R} (G : ModuleDGFunctorToModule B C) : ModuleDGFunctorToModule A C where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  mapCochain M N n := (G.mapCochain (F.toFunctor.obj M) (F.toFunctor.obj N) n).comp (F.mapCochain M N n)
  map_ofHom f := by
    exact (congrArg (G.mapCochain _ _ 0) (F.map_ofHom f)).trans (G.map_ofHom (F.toFunctor.map f))
  map_comp f g h := by
    exact (congrArg (G.mapCochain _ _ _) (F.map_comp f g h)).trans (G.map_comp (F.map f) (F.map g) h)
  map_differential f := by
    exact (G.map_differential (F.map f)).trans (congrArg (G.mapCochain _ _ _) (F.map_differential f))

end ModuleDGFunctorToModule
end DGAlgebra

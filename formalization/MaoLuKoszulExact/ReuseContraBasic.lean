import MaoLuKoszulPerfect

open DGAlgebra

/-! Contravariant DG functors whose homogeneous maps retain the output module action. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact
variable {R : Type u} [CommRing R]

structure ModuleDGContravariantToModule (A B : Algebra R) where
  toFunctor : (LeftModule A)ᵒᵖ ⥤ LeftModule B
  mapCochain (M N : LeftModule A) (n : ℤ) :
    aLinearCochains M N n →ₗ[R]
      aLinearCochains (toFunctor.obj (Opposite.op N)) (toFunctor.obj (Opposite.op M)) n
  map_ofHom {M N : LeftModule A} (f : M ⟶ N) :
    mapCochain M N 0 (strictMapToModuleCocycle f).val =
      (strictMapToModuleCocycle (toFunctor.map f.op)).val
  map_comp {M N P : LeftModule A} {n m k : ℤ}
    (f : aLinearCochains M N n) (g : aLinearCochains N P m) (h : n + m = k) :
    mapCochain M P k (moduleCochainComp f g h) =
      (n * m).negOnePow • moduleCochainComp (mapCochain N P m g) (mapCochain M N n f) (by omega)
  map_differential {M N : LeftModule A} {n : ℤ} (f : aLinearCochains M N n) :
    moduleHomDifferential (toFunctor.obj (Opposite.op N)) (toFunctor.obj (Opposite.op M))
      n (n + 1) (mapCochain M N n f) =
      mapCochain M N (n + 1) (moduleHomDifferential M N n (n + 1) f)

namespace ModuleDGContravariantToModule
variable {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

abbrev map {M N : LeftModule A} {n : ℤ} (f : aLinearCochains M N n) := F.mapCochain M N n f

theorem map_differential' {M N : LeftModule A} {n m : ℤ} (h : n + 1 = m)
    (f : aLinearCochains M N n) :
    moduleHomDifferential (F.toFunctor.obj (Opposite.op N)) (F.toFunctor.obj (Opposite.op M)) n m (F.map f) =
      F.map (moduleHomDifferential M N n m f) := by
  subst m
  exact F.map_differential f

instance toFunctor_additive : F.toFunctor.Additive where
  map_add := by
    intro M N f g
    have h : (strictMapToModuleCocycle (f.unop + g.unop)).val =
        (strictMapToModuleCocycle f.unop).val + (strictMapToModuleCocycle g.unop).val := by
      apply Subtype.ext
      change Cochain.ofHom (f.unop + g.unop).hom = Cochain.ofHom f.unop.hom + Cochain.ofHom g.unop.hom
      rw [leftModule_add_hom, Cochain.ofHom_add]
    apply Mod_.hom_ext
    apply Cochain.ofHom_injective
    calc
      _ = (F.map (strictMapToModuleCocycle (f.unop + g.unop)).val).val :=
        (congrArg Subtype.val (F.map_ofHom (f.unop + g.unop))).symm
      _ = (F.map ((strictMapToModuleCocycle f.unop).val + (strictMapToModuleCocycle g.unop).val)).val :=
        congrArg (fun z => (F.mapCochain N.unop M.unop 0 z).val) h
      _ = (F.map (strictMapToModuleCocycle f.unop).val).val +
          (F.map (strictMapToModuleCocycle g.unop).val).val :=
        congrArg Subtype.val ((F.mapCochain N.unop M.unop 0).map_add _ _)
      _ = Cochain.ofHom (F.toFunctor.map f + F.toFunctor.map g).hom := by
        rw [leftModule_add_hom, Cochain.ofHom_add]
        exact congrArg₂ (· + ·) (congrArg Subtype.val (F.map_ofHom f.unop))
          (congrArg Subtype.val (F.map_ofHom g.unop))

instance toFunctor_linear : F.toFunctor.Linear R where
  map_smul f r := by
    have h : (strictMapToModuleCocycle (r • f.unop)).val = r • (strictMapToModuleCocycle f.unop).val := by
      apply Subtype.ext
      change Cochain.ofHom (r • f.unop).hom = r • Cochain.ofHom f.unop.hom
      rw [leftModule_smul_hom, cochain_ofHom_smul]
    apply Mod_.hom_ext
    apply Cochain.ofHom_injective
    calc
      _ = (F.map (strictMapToModuleCocycle (r • f.unop)).val).val :=
        (congrArg Subtype.val (F.map_ofHom (r • f.unop))).symm
      _ = (F.map (r • (strictMapToModuleCocycle f.unop).val)).val :=
        congrArg (fun z => (F.mapCochain _ _ 0 z).val) h
      _ = r • (F.map (strictMapToModuleCocycle f.unop).val).val :=
        congrArg Subtype.val ((F.mapCochain _ _ 0).map_smul r _)
      _ = Cochain.ofHom (r • F.toFunctor.map f).hom := by
        rw [leftModule_smul_hom, cochain_ofHom_smul]
        exact congrArg (r • ·) (congrArg Subtype.val (F.map_ofHom f.unop))

theorem homotopic {M N : LeftModule A} {f g : M ⟶ N} (h : ModuleHomotopic f g) :
    ModuleHomotopic (F.toFunctor.map f.op) (F.toFunctor.map g.op) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨F.map s, ?_⟩
  have hδ : moduleHomDifferential M N (-1) 0 s =
      (strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val := Subtype.ext hs
  have ht : moduleHomDifferential (F.toFunctor.obj (Opposite.op N)) (F.toFunctor.obj (Opposite.op M))
      (-1) 0 (F.map s) = (strictMapToModuleCocycle (F.toFunctor.map f.op)).val -
        (strictMapToModuleCocycle (F.toFunctor.map g.op)).val := by
    rw [F.map_differential' (by decide), hδ]
    exact ((F.mapCochain M N 0).map_sub (strictMapToModuleCocycle f).val
      (strictMapToModuleCocycle g).val).trans (congrArg₂ (· - ·) (F.map_ofHom f) (F.map_ofHom g))
  exact congrArg Subtype.val ht

def toHomotopyContravariant : ModuleHomotopyCategory A ⥤ (ModuleHomotopyCategory B)ᵒᵖ :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation A)
    (F.toFunctor.rightOp ⋙ (toModuleHomotopy B).op) (fun _ _ _ _ h => by
      apply Quiver.Hom.unop_inj
      exact (toModuleHomotopy_map_eq_iff B _ _).2 (F.homotopic h))

def toHomotopy : (ModuleHomotopyCategory A)ᵒᵖ ⥤ ModuleHomotopyCategory B :=
  F.toHomotopyContravariant.leftOp

def toHomotopyFactors : (toModuleHomotopy A).op ⋙ F.toHomotopy ≅ F.toFunctor ⋙ toModuleHomotopy B :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.id_comp, Category.comp_id]
    rfl)

end ModuleDGContravariantToModule
end MaoLuKoszulExact

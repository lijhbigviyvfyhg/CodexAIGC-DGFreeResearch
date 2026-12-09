import MaoLuDGSupport.ModuleConeCochainDecomposition
import MaoLuDGSupport.ModuleConeFromCochainDecomposition

universe u
open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

structure ModuleDGFunctor (A : Algebra R) where
  toFunctor : LeftModule A ⥤ Complex.{u, u} R
  mapCochain (M N : LeftModule A) (n : ℤ) :
    aLinearCochains M N n →ₗ[R] Cochain (toFunctor.obj M) (toFunctor.obj N) n
  map_ofHom {M N : LeftModule A} (f : M ⟶ N) :
    mapCochain M N 0 (strictMapToModuleCocycle f).val = Cochain.ofHom (toFunctor.map f)
  map_comp {M N P : LeftModule A} {n m k : ℤ}
    (f : aLinearCochains M N n) (g : aLinearCochains N P m) (h : n + m = k) :
    mapCochain M P k (moduleCochainComp f g h) =
      (mapCochain M N n f).comp (mapCochain N P m g) h
  map_differential {M N : LeftModule A} {n : ℤ} (f : aLinearCochains M N n) :
    δ n (n + 1) (mapCochain M N n f) =
      mapCochain M N (n + 1) (moduleHomDifferential M N n (n + 1) f)

namespace ModuleDGFunctor
variable {A : Algebra R} (F : ModuleDGFunctor A)

abbrev map {M N : LeftModule A} {n : ℤ} (f : aLinearCochains M N n) :=
  F.mapCochain M N n f

theorem map_differential' {M N : LeftModule A} {n m : ℤ} (h : n + 1 = m)
    (f : aLinearCochains M N n) :
    δ n m (F.map f) = F.map (moduleHomDifferential M N n m f) := by
  subst m
  exact F.map_differential f

theorem coneInl_differential {M N : LeftModule A} (f : M ⟶ N) :
    δ (-1) 0 (F.map (moduleConeInlCochain f)) =
      Cochain.ofHom (F.toFunctor.map f ≫ F.toFunctor.map (moduleConeInr f)) := by
  have hd : δ (-1) 0 (F.map (moduleConeInlCochain f)) =
      F.map (moduleHomDifferential M (moduleCone f) (-1) 0 (moduleConeInlCochain f)) := by
    simpa only [Int.reduceNeg, Int.reduceAdd] using F.map_differential (moduleConeInlCochain f)
  rw [hd, moduleConeInl_δ]
  change F.map (strictMapToModuleCocycle (f ≫ moduleConeInr f)).val = _
  calc
    _ = Cochain.ofHom (F.toFunctor.map (f ≫ moduleConeInr f)) := F.map_ofHom _
    _ = _ := congrArg Cochain.ofHom (F.toFunctor.map_comp f (moduleConeInr f))

def coneHom {M N : LeftModule A} (f : M ⟶ N) :
    mappingCone (F.toFunctor.map f) ⟶ F.toFunctor.obj (moduleCone f) :=
  mappingCone.desc (F.toFunctor.map f) (F.map (moduleConeInlCochain f))
    (F.toFunctor.map (moduleConeInr f)) (F.coneInl_differential f)

theorem coneFst_differential {M N : LeftModule A} (f : M ⟶ N) :
    δ 1 2 (F.map (moduleConeFstCochain f)) = 0 := by
  rw [F.map_differential' (by decide)]
  have h : moduleHomDifferential (moduleCone f) M 1 2 (moduleConeFstCochain f) = 0 :=
    Subtype.ext ((mappingCone.fst f.hom).δ_eq_zero 2)
  rw [h]
  exact map_zero _

theorem coneSnd_differential {M N : LeftModule A} (f : M ⟶ N) :
    δ 0 1 (F.map (moduleConeSndCochain f)) +
      (F.map (moduleConeFstCochain f)).comp (Cochain.ofHom (F.toFunctor.map f)) (add_zero 1) = 0 := by
  have h : moduleHomDifferential (moduleCone f) N 0 1 (moduleConeSndCochain f) +
      moduleCochainComp (moduleConeFstCochain f) (strictMapToModuleCocycle f).val (add_zero 1) = 0 := by
    apply Subtype.ext
    change δ 0 1 (mappingCone.snd f.hom) +
      (mappingCone.fst f.hom).val.comp (Cochain.ofHom f.hom) (add_zero 1) = 0
    rw [mappingCone.δ_snd, neg_add_cancel]
  have hf := congrArg (F.mapCochain (moduleCone f) N 1) h
  rw [F.map_differential' (by decide)]
  simpa only [map_add, F.map_comp, F.map_ofHom, map_zero] using hf

def coneInv {M N : LeftModule A} (f : M ⟶ N) :
    F.toFunctor.obj (moduleCone f) ⟶ mappingCone (F.toFunctor.map f) :=
  mappingCone.lift (F.toFunctor.map f)
    (Cocycle.mk (F.map (moduleConeFstCochain f)) 2 rfl (F.coneFst_differential f))
    (F.map (moduleConeSndCochain f)) (F.coneSnd_differential f)

end ModuleDGFunctor
end DGAlgebra

import DGAlgebra.ModuleCochainShiftLeft
import DGAlgebra.ModuleConeLift
import DGAlgebra.ModuleDistinguished
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-! Rotation of the book's positive-projection standard DG-module triangle. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

theorem mappingCone_triangle_mor₃_eq (f : M ⟶ N) :
    (mappingCone.triangle f.hom).mor₃ = -coneProjectionUnderlying f := by
  apply Cochain.ofHom_injective
  rw [Cochain.ofHom_neg, coneProjectionUnderlying_cochain]
  change (Cochain.ofHom (Cocycle.homOf
    ((-mappingCone.fst f.hom).rightShift 1 0 (zero_add 1)))) = _
  rw [Cocycle.cochain_ofHom_homOf_eq_coe, Cocycle.rightShift_coe,
    Cocycle.coe_neg, Cochain.rightShift_neg]

def moduleConeRotateHom (f : M ⟶ N) :
    shiftModule M 1 ⟶ moduleCone (moduleConeInr f) := by
  letI : Mod_Class A.X (M.X⟦(1 : ℤ)⟧) := (shiftModule M 1).mod
  letI : Mod_Class A.X (mappingCone (mappingCone.inr f.hom)) :=
    (moduleCone (moduleConeInr f)).mod
  let g := -(mappingCone.rotateHomotopyEquiv f.hom).hom
  have hmod : IsMod_Hom A.X g :=
    (isALinear_ofHom_iff (M := shiftModule M 1) (N := moduleCone (moduleConeInr f)) g).1 (by
      dsimp only [g]
      rw [Cochain.ofHom_neg]
      apply (aLinearCochains (shiftModule M 1) (moduleCone (moduleConeInr f)) 0).neg_mem
      change IsALinear (M := shiftModule M 1) (N := moduleCone (moduleConeInr f))
        (Cochain.ofHom (mappingCone.lift _ _ _ _))
      rw [mappingCone.ofHom_lift]
      have h := (moduleConeLiftCochain (moduleConeInr f)
        (-moduleCochainLeftShift ⟨Cochain.ofHom f.hom, isALinear_strictMap f⟩ 1 1 (zero_add 1))
        (-moduleCochainLeftShift (moduleConeInlCochain f) 1 0 (neg_add_cancel 1))
        (zero_add 1)).property
      simpa only [moduleConeLiftCochain_val, Submodule.coe_neg, moduleCochainLeftShift_val,
        Cocycle.coe_neg, Cocycle.leftShift_coe, Cocycle.ofHom_coe] using h)
  exact Mod_.Hom.mk' g hmod.smul_hom

def moduleConeRotateInv (f : M ⟶ N) :
    moduleCone (moduleConeInr f) ⟶ shiftModule M 1 := by
  letI : Mod_Class A.X (M.X⟦(1 : ℤ)⟧) := (shiftModule M 1).mod
  letI : Mod_Class A.X (mappingCone (mappingCone.inr f.hom)) :=
    (moduleCone (moduleConeInr f)).mod
  let g := -(mappingCone.rotateHomotopyEquiv f.hom).inv
  have hmod : IsMod_Hom A.X g :=
    (isALinear_ofHom_iff (M := moduleCone (moduleConeInr f)) (N := shiftModule M 1) g).1 (by
      dsimp only [g]
      rw [Cochain.ofHom_neg]
      apply (aLinearCochains (moduleCone (moduleConeInr f)) (shiftModule M 1) 0).neg_mem
      dsimp only [mappingCone.rotateHomotopyEquiv]
      rw [mappingCone.ofHom_desc, mappingCone_triangle_mor₃_eq]
      exact (moduleConeDescCochain (moduleConeInr f) 0
        ⟨Cochain.ofHom (-moduleConeProj f).hom, isALinear_strictMap (-moduleConeProj f)⟩
        (neg_add_cancel 1)).property)
  exact Mod_.Hom.mk' g hmod.smul_hom

@[simp]
theorem moduleConeRotateHom_hom (f : M ⟶ N) :
    (moduleConeRotateHom f).hom = -(mappingCone.rotateHomotopyEquiv f.hom).hom := rfl

@[simp]
theorem moduleConeRotateInv_hom (f : M ⟶ N) :
    (moduleConeRotateInv f).hom = -(mappingCone.rotateHomotopyEquiv f.hom).inv := rfl

theorem cochain_ofHomotopy_equiv_symm {K L : Complex.{u, u} R} (f g : K ⟶ L)
    (s : {z : Cochain K L (-1) // Cochain.ofHom f = δ (-1) 0 z + Cochain.ofHom g}) :
    Cochain.ofHomotopy ((Cochain.equivHomotopy f g).symm s) = s.val :=
  congrArg Subtype.val ((Cochain.equivHomotopy f g).apply_symm_apply s)

theorem moduleConeRotateHom_inv (f : M ⟶ N) :
    moduleConeRotateHom f ≫ moduleConeRotateInv f = 𝟙 (shiftModule M 1) := by
  apply Mod_.hom_ext
  change (-(mappingCone.rotateHomotopyEquiv f.hom).hom) ≫
    (-(mappingCone.rotateHomotopyEquiv f.hom).inv) = 𝟙 _
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
  apply Cochain.ofHom_injective
  apply sub_eq_zero.mp
  have h := δ_ofHomotopy (mappingCone.rotateHomotopyEquiv f.hom).homotopyHomInvId
  simpa only [mappingCone.rotateHomotopyEquiv, Cochain.ofHomotopy_ofEq, δ_zero] using h.symm

def moduleConeRotateContraction (f : M ⟶ N) :
    aLinearCochains (moduleCone (moduleConeInr f)) (moduleCone (moduleConeInr f)) (-1) :=
  -moduleCochainComp (moduleConeSndCochain (moduleConeInr f))
    (moduleCochainComp (moduleConeSndCochain f)
      (moduleConeInlCochain (moduleConeInr f)) (zero_add (-1))) (zero_add (-1))

theorem moduleConeRotateInv_hom_homotopic (f : M ⟶ N) :
    ModuleHomotopic (moduleConeRotateInv f ≫ moduleConeRotateHom f)
      (𝟙 (moduleCone (moduleConeInr f))) := by
  refine ⟨moduleConeRotateContraction f, ?_⟩
  have h := δ_ofHomotopy (mappingCone.rotateHomotopyEquiv f.hom).homotopyInvHomId
  rw [mappingCone.rotateHomotopyEquiv, cochain_ofHomotopy_equiv_symm] at h
  change δ (-1) 0 (-((mappingCone.snd (mappingCone.inr f.hom)).comp
    ((mappingCone.snd f.hom).comp (mappingCone.inl (mappingCone.inr f.hom)) (zero_add (-1)))
      (zero_add (-1)))) = _
  simpa only [Mod_.comp_hom', moduleConeRotateHom_hom, moduleConeRotateInv_hom,
    Preadditive.neg_comp, Preadditive.comp_neg, neg_neg] using h

def moduleConeRotateCommHomotopy (f : M ⟶ N) :
    aLinearCochains (moduleCone f) (moduleCone (moduleConeInr f)) (-1) :=
  -moduleCochainComp (moduleConeSndCochain f)
    (moduleConeInlCochain (moduleConeInr f)) (zero_add (-1))

theorem moduleConeRotate_comm₂_homotopic (f : M ⟶ N) :
    ModuleHomotopic (moduleConeProj f ≫ moduleConeRotateHom f)
      (moduleConeInr (moduleConeInr f)) := by
  refine ⟨moduleConeRotateCommHomotopy f, ?_⟩
  have h := δ_ofHomotopy (mappingCone.rotateHomotopyEquivComm₂Homotopy f.hom)
  rw [mappingCone.rotateHomotopyEquivComm₂Homotopy, cochain_ofHomotopy_equiv_symm] at h
  dsimp only [Subtype.coe_mk] at h
  rw [mappingCone_triangle_mor₃_eq] at h
  change δ (-1) 0 (-((mappingCone.snd f.hom).comp
    (mappingCone.inl (mappingCone.inr f.hom)) (zero_add (-1)))) = _
  simpa only [Mod_.comp_hom', moduleConeRotateHom_hom, Preadditive.neg_comp,
    Preadditive.comp_neg] using h

theorem moduleConeRotate_comm₃ (f : M ⟶ N) :
    moduleConeRotateHom f ≫ moduleConeProj (moduleConeInr f) =
      -(moduleShiftFunctor (A := A) 1).map f := by
  apply Mod_.hom_ext
  have h := mappingCone.rotateHomotopyEquiv_comm₃ f.hom
  change (mappingCone.rotateHomotopyEquiv f.hom).hom ≫
    (mappingCone.triangle (moduleConeInr f).hom).mor₃ = _ at h
  rw [mappingCone_triangle_mor₃_eq (moduleConeInr f)] at h
  simpa only [Mod_.comp_hom', moduleConeRotateHom_hom, leftModule_neg_hom,
    moduleShiftFunctor_map_hom, Preadditive.neg_comp, Preadditive.comp_neg] using h

def homotopyConeRotateIso (f : M ⟶ N) :
    (toModuleHomotopy A).obj (shiftModule M 1) ≅
      (toModuleHomotopy A).obj (moduleCone (moduleConeInr f)) where
  hom := (toModuleHomotopy A).map (moduleConeRotateHom f)
  inv := (toModuleHomotopy A).map (moduleConeRotateInv f)
  hom_inv_id := by
    rw [← Functor.map_comp, moduleConeRotateHom_inv, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    rw [← Functor.map_comp,
      (toModuleHomotopy_map_eq_iff A _ _).2 (moduleConeRotateInv_hom_homotopic f),
      CategoryTheory.Functor.map_id]

set_option maxHeartbeats 1200000 in
def homotopyStandardTriangleRotateIso (f : M ⟶ N) :
    (homotopyStandardTriangle f).rotate ≅ homotopyStandardTriangle (moduleConeInr f) :=
  CategoryTheory.Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (((toModuleHomotopy A).commShiftIso (1 : ℤ)).symm.app M ≪≫ homotopyConeRotateIso f)
    (by simp [homotopyStandardTriangle, moduleStandardTriangle, Functor.mapTriangle])
    (by
      change ((toModuleHomotopy A).map (moduleConeProj f) ≫
        ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app M) ≫
          (((toModuleHomotopy A).commShiftIso (1 : ℤ)).inv.app M ≫
            (toModuleHomotopy A).map (moduleConeRotateHom f)) =
        𝟙 _ ≫ (toModuleHomotopy A).map (moduleConeInr (moduleConeInr f))
      rw [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp, ← Functor.map_comp]
      exact (toModuleHomotopy_map_eq_iff A _ _).2 (moduleConeRotate_comm₂_homotopic f))
    (by
      change (-((CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map
          ((toModuleHomotopy A).map f))) ≫
            (CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map (𝟙 _) =
        (((toModuleHomotopy A).commShiftIso (1 : ℤ)).inv.app M ≫
          (toModuleHomotopy A).map (moduleConeRotateHom f)) ≫
            ((toModuleHomotopy A).map (moduleConeProj (moduleConeInr f)) ≫
              ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app N)
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc,
        ← Functor.map_comp_assoc, moduleConeRotate_comm₃, Functor.map_neg,
        Preadditive.neg_comp]
      change -((CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map
        ((toModuleHomotopy A).map f)) =
          ((toModuleHomotopy A).commShiftIso (1 : ℤ)).inv.app M ≫
            (-((toModuleHomotopy A).map
              ((CategoryTheory.shiftFunctor (LeftModule A) (1 : ℤ)).map f) ≫
                ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app N))
      rw [Functor.commShiftIso_hom_naturality, Preadditive.comp_neg,
        Iso.inv_hom_id_app_assoc])

theorem moduleDistinguished_rotate {T : CategoryTheory.Pretriangulated.Triangle
    (ModuleHomotopyCategory A)} (hT : T ∈ moduleDistinguishedTriangles A) :
    T.rotate ∈ moduleDistinguishedTriangles A := by
  obtain ⟨M, N, f, ⟨e⟩⟩ := hT
  exact ⟨N, moduleCone f, moduleConeInr f,
    ⟨(CategoryTheory.Pretriangulated.rotate _).mapIso e ≪≫
      homotopyStandardTriangleRotateIso f⟩⟩

end DGAlgebra

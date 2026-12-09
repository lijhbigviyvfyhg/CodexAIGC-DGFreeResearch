import DGAlgebra.ModuleConeArrow
import DGAlgebra.ModuleConeLift
import DGAlgebra.ModuleConeRotate
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated

/-! A-linear comparison of the two iterated cones in the octahedron. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N P : LeftModule A}

def moduleConeCompFirst (f : M ⟶ N) (g : N ⟶ P) :
    moduleCone f ⟶ moduleCone (f ≫ g) :=
  moduleConeMap f (f ≫ g) (𝟙 _) g (by simp)

def moduleConeCompSecond (f : M ⟶ N) (g : N ⟶ P) :
    moduleCone (f ≫ g) ⟶ moduleCone g :=
  moduleConeMap (f ≫ g) g f (𝟙 _) (by simp)

def moduleConeCompHom (f : M ⟶ N) (g : N ⟶ P) :
    moduleCone g ⟶ moduleCone (moduleConeCompFirst f g) := by
  letI : Mod_Class A.X (mappingCone g.hom) := (moduleCone g).mod
  letI : Mod_Class A.X (mappingCone (mappingConeCompTriangle f.hom g.hom).mor₁) :=
    (moduleCone (moduleConeCompFirst f g)).mod
  let α : aLinearCochains (moduleCone g) (moduleCone f) 1 :=
    moduleConeDescCochain g
      ⟨Cochain.ofHom (moduleConeInr f).hom, isALinear_strictMap (moduleConeInr f)⟩ 0 (zero_add 1)
  let β : aLinearCochains (moduleCone g) (moduleCone (f ≫ g)) 0 :=
    moduleConeDescCochain g 0
      ⟨Cochain.ofHom (moduleConeInr (f ≫ g)).hom,
        isALinear_strictMap (moduleConeInr (f ≫ g))⟩ (neg_add_cancel 1)
  let e := (mappingConeCompHomotopyEquiv f.hom g.hom).hom
  have hmod : IsMod_Hom A.X e :=
    (isALinear_ofHom_iff (M := moduleCone g) (N := moduleCone (moduleConeCompFirst f g)) e).1 (by
      dsimp only [e, mappingConeCompHomotopyEquiv, MappingConeCompHomotopyEquiv.hom]
      rw [mappingCone.ofHom_lift]
      exact (moduleConeLiftCochain (moduleConeCompFirst f g) α β (zero_add 1)).property)
  exact Mod_.Hom.mk' e hmod.smul_hom

def moduleConeCompInv (f : M ⟶ N) (g : N ⟶ P) :
    moduleCone (moduleConeCompFirst f g) ⟶ moduleCone g := by
  letI : Mod_Class A.X (mappingCone g.hom) := (moduleCone g).mod
  letI : Mod_Class A.X (mappingCone (mappingConeCompTriangle f.hom g.hom).mor₁) :=
    (moduleCone (moduleConeCompFirst f g)).mod
  let α : aLinearCochains (moduleCone f) (moduleCone g) (-1) :=
    moduleCochainComp (moduleConeSndCochain f) (moduleConeInlCochain g) (zero_add (-1))
  let β : aLinearCochains (moduleCone (f ≫ g)) (moduleCone g) 0 :=
    moduleConeDescCochain (f ≫ g)
      (moduleCochainComp ⟨Cochain.ofHom f.hom, isALinear_strictMap f⟩
        (moduleConeInlCochain g) (zero_add (-1)))
      ⟨Cochain.ofHom (moduleConeInr g).hom, isALinear_strictMap (moduleConeInr g)⟩
      (neg_add_cancel 1)
  let e := (mappingConeCompHomotopyEquiv f.hom g.hom).inv
  have hmod : IsMod_Hom A.X e :=
    (isALinear_ofHom_iff (M := moduleCone (moduleConeCompFirst f g)) (N := moduleCone g) e).1 (by
      dsimp only [e, mappingConeCompHomotopyEquiv, MappingConeCompHomotopyEquiv.inv]
      rw [mappingCone.ofHom_desc, mappingCone.ofHom_desc]
      exact (moduleConeDescCochain (moduleConeCompFirst f g) α β (neg_add_cancel 1)).property)
  exact Mod_.Hom.mk' e hmod.smul_hom

@[simp]
theorem moduleConeCompHom_hom (f : M ⟶ N) (g : N ⟶ P) :
    (moduleConeCompHom f g).hom = (mappingConeCompHomotopyEquiv f.hom g.hom).hom := rfl

@[simp]
theorem moduleConeCompInv_hom (f : M ⟶ N) (g : N ⟶ P) :
    (moduleConeCompInv f g).hom = (mappingConeCompHomotopyEquiv f.hom g.hom).inv := rfl

theorem moduleConeCompHom_inv (f : M ⟶ N) (g : N ⟶ P) :
    moduleConeCompHom f g ≫ moduleConeCompInv f g = 𝟙 (moduleCone g) := by
  apply Mod_.hom_ext
  exact mappingConeCompHomotopyEquiv_hom_inv_id f.hom g.hom

def moduleConeCompContraction (f : M ⟶ N) (g : N ⟶ P) :
    aLinearCochains (moduleCone (moduleConeCompFirst f g))
      (moduleCone (moduleConeCompFirst f g)) (-1) :=
  -moduleCochainComp (moduleConeSndCochain (moduleConeCompFirst f g))
    (moduleCochainComp (moduleConeFstCochain (f ≫ g))
      (moduleCochainComp (moduleConeInlCochain f)
        (moduleConeInlCochain (moduleConeCompFirst f g)) (by decide))
      (show 1 + (-2) = -1 by decide)) (zero_add (-1))

theorem moduleConeCompInv_hom_homotopic (f : M ⟶ N) (g : N ⟶ P) :
    ModuleHomotopic (moduleConeCompInv f g ≫ moduleConeCompHom f g)
      (𝟙 (moduleCone (moduleConeCompFirst f g))) := by
  refine ⟨moduleConeCompContraction f g, ?_⟩
  have h := δ_ofHomotopy (mappingConeCompHomotopyEquiv f.hom g.hom).homotopyInvHomId
  rw [mappingConeCompHomotopyEquiv, MappingConeCompHomotopyEquiv.homotopyInvHomId,
    cochain_ofHomotopy_equiv_symm] at h
  exact h

theorem moduleConeComp_comm₁ (f : M ⟶ N) (g : N ⟶ P) :
    moduleConeInr (moduleConeCompFirst f g) ≫ moduleConeCompInv f g =
      moduleConeCompSecond f g := by
  apply Mod_.hom_ext
  exact mappingConeCompHomotopyEquiv_comm₁ f.hom g.hom

theorem moduleConeComp_comm₂ (f : M ⟶ N) (g : N ⟶ P) :
    moduleConeCompHom f g ≫ moduleConeProj (moduleConeCompFirst f g) =
      moduleConeProj g ≫ (moduleShiftFunctor (A := A) 1).map (moduleConeInr f) := by
  apply Mod_.hom_ext
  have h := mappingConeCompHomotopyEquiv_comm₂ f.hom g.hom
  change (mappingConeCompHomotopyEquiv f.hom g.hom).hom ≫
    (mappingCone.triangle (moduleConeCompFirst f g).hom).mor₃ =
      (mappingCone.triangle g.hom).mor₃ ≫ (mappingCone.inr f.hom)⟦(1 : ℤ)⟧' at h
  rw [mappingCone_triangle_mor₃_eq, mappingCone_triangle_mor₃_eq] at h
  simpa only [Preadditive.neg_comp, Preadditive.comp_neg, neg_inj,
    Mod_.comp_hom', moduleConeCompHom_hom, moduleShiftFunctor_map_hom] using h

def homotopyConeCompIso (f : M ⟶ N) (g : N ⟶ P) :
    (toModuleHomotopy A).obj (moduleCone g) ≅
      (toModuleHomotopy A).obj (moduleCone (moduleConeCompFirst f g)) where
  hom := (toModuleHomotopy A).map (moduleConeCompHom f g)
  inv := (toModuleHomotopy A).map (moduleConeCompInv f g)
  hom_inv_id := by
    rw [← Functor.map_comp, moduleConeCompHom_inv, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    rw [← Functor.map_comp,
      (toModuleHomotopy_map_eq_iff A _ _).2 (moduleConeCompInv_hom_homotopic f g),
      CategoryTheory.Functor.map_id]

def moduleConeCompTriangle (f : M ⟶ N) (g : N ⟶ P) :
    CategoryTheory.Pretriangulated.Triangle (LeftModule A) :=
  CategoryTheory.Pretriangulated.Triangle.mk (moduleConeCompFirst f g)
    (moduleConeCompSecond f g)
    (moduleConeProj g ≫ (moduleShiftFunctor (A := A) 1).map (moduleConeInr f))

def homotopyConeCompTriangle (f : M ⟶ N) (g : N ⟶ P) :
    CategoryTheory.Pretriangulated.Triangle (ModuleHomotopyCategory A) :=
  (toModuleHomotopy A).mapTriangle.obj (moduleConeCompTriangle f g)

def homotopyConeCompTriangleIso (f : M ⟶ N) (g : N ⟶ P) :
    homotopyConeCompTriangle f g ≅ homotopyStandardTriangle (moduleConeCompFirst f g) := by
  refine CategoryTheory.Pretriangulated.Triangle.isoMk _ _
    (Iso.refl _) (Iso.refl _) (homotopyConeCompIso f g) ?_ ?_ ?_
  · simp [homotopyConeCompTriangle, moduleConeCompTriangle, homotopyStandardTriangle,
      moduleStandardTriangle, Functor.mapTriangle]
  · change (toModuleHomotopy A).map (moduleConeCompSecond f g) ≫
      (homotopyConeCompIso f g).hom =
        𝟙 _ ≫ (toModuleHomotopy A).map (moduleConeInr (moduleConeCompFirst f g))
    rw [Category.id_comp, ← cancel_mono (homotopyConeCompIso f g).inv,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change (toModuleHomotopy A).map (moduleConeCompSecond f g) =
      (toModuleHomotopy A).map (moduleConeInr (moduleConeCompFirst f g)) ≫
        (toModuleHomotopy A).map (moduleConeCompInv f g)
    rw [← Functor.map_comp, moduleConeComp_comm₁]
  · change ((toModuleHomotopy A).map
      (moduleConeProj g ≫ (moduleShiftFunctor (A := A) 1).map (moduleConeInr f)) ≫
        ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app (moduleCone f)) ≫
          (CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map (𝟙 _) =
      (toModuleHomotopy A).map (moduleConeCompHom f g) ≫
        ((toModuleHomotopy A).map (moduleConeProj (moduleConeCompFirst f g)) ≫
          ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app (moduleCone f))
    rw [CategoryTheory.Functor.map_id]
    trans (toModuleHomotopy A).map
      (moduleConeProj g ≫ (moduleShiftFunctor (A := A) 1).map (moduleConeInr f)) ≫
        ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app (moduleCone f)
    · exact Category.comp_id _
    · rw [← Category.assoc, ← Functor.map_comp, moduleConeComp_comm₂]

theorem homotopyConeCompTriangle_distinguished (f : M ⟶ N) (g : N ⟶ P) :
    homotopyConeCompTriangle f g ∈ moduleDistinguishedTriangles A :=
  moduleDistinguished_isomorphic (moduleStandardTriangle_distinguished (moduleConeCompFirst f g))
    (homotopyConeCompTriangleIso f g)

end DGAlgebra

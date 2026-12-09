import DGAlgebra.ModuleHomological

/-! Strict representatives of homotopy fibers and their distinguished triangles. -/

universe u
open CategoryTheory HomologicalComplex Limits
open CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

def moduleFiber (f : M ⟶ N) : LeftModule A := shiftModule (moduleCone f) (-1)

def moduleFiberShiftIso (f : M ⟶ N) :
    (toModuleHomotopy A).obj (moduleFiber f) ≅
      (homotopyStandardTriangle f).invRotate.obj₁ := by
  change (toModuleHomotopy A).obj (shiftModule (moduleCone f) (-1)) ≅
    ((toModuleHomotopy A).obj (moduleCone f))⟦(-1 : ℤ)⟧
  exact ((toModuleHomotopy A).commShiftIso (-1 : ℤ)).app (moduleCone f)

def moduleFiberProjection (f : M ⟶ N) : moduleFiber f ⟶ M :=
  (toModuleHomotopy A).preimage
    ((moduleFiberShiftIso f).hom ≫ (homotopyStandardTriangle f).invRotate.mor₁)

theorem moduleFiberProjection_map (f : M ⟶ N) :
    (toModuleHomotopy A).map (moduleFiberProjection f) =
      (moduleFiberShiftIso f).hom ≫ (homotopyStandardTriangle f).invRotate.mor₁ :=
  (toModuleHomotopy A).map_preimage _

def homotopyFiberTriangle (f : M ⟶ N) : Triangle (ModuleHomotopyCategory A) :=
  Triangle.mk ((toModuleHomotopy A).map (moduleFiberProjection f))
    ((toModuleHomotopy A).map f)
    ((homotopyStandardTriangle f).invRotate.mor₃ ≫
      (CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map
        (moduleFiberShiftIso f).inv)

def homotopyFiberTriangleIso (f : M ⟶ N) :
    homotopyFiberTriangle f ≅ (homotopyStandardTriangle f).invRotate := by
  refine Triangle.isoMk _ _ (moduleFiberShiftIso f) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · change (toModuleHomotopy A).map (moduleFiberProjection f) ≫ 𝟙 _ = _
    rw [Category.comp_id, moduleFiberProjection_map]
  · change (toModuleHomotopy A).map f ≫ 𝟙 _ = 𝟙 _ ≫ (toModuleHomotopy A).map f
    simp
  · change (_ ≫ (CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map
      (moduleFiberShiftIso f).inv) ≫
        (CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map
          (moduleFiberShiftIso f).hom = 𝟙 _ ≫ _
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]

theorem homotopyFiberTriangle_distinguished (f : M ⟶ N) :
    homotopyFiberTriangle f ∈ distTriang (ModuleHomotopyCategory A) :=
  moduleDistinguished_isomorphic
    (inv_rot_of_distTriang (homotopyStandardTriangle f) (moduleStandardTriangle_distinguished f))
    (homotopyFiberTriangleIso f)

theorem moduleFiber_comp_nullHomotopic (f : M ⟶ N) :
    ModuleHomotopic (moduleFiberProjection f ≫ f) 0 := by
  apply (toModuleHomotopy_map_eq_iff A _ _).1
  rw [Functor.map_comp, Functor.map_zero]
  exact comp_distTriang_mor_zero₁₂ (homotopyFiberTriangle f)
    (homotopyFiberTriangle_distinguished f)

theorem homotopyFiberTriangle_cohomology_exact (f : M ⟶ N) (n : ℤ) :
    ((shortComplexOfDistTriangle (homotopyFiberTriangle f)
      (homotopyFiberTriangle_distinguished f)).map (homotopyModuleCohomology A n)).Exact :=
  (homotopyModuleCohomology A n).map_distinguished_exact _
    (homotopyFiberTriangle_distinguished f)

end DGAlgebra

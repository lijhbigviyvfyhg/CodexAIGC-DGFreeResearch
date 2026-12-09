import DGAlgebra.ModuleHomological
import DGAlgebra.ModuleShiftForget
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! Acyclic DG modules form a triangulated subcategory, whose cone class is quasi-isomorphisms. -/

universe u

open CategoryTheory HomologicalComplex Limits
open CategoryTheory.Pretriangulated
open scoped ZeroObject

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

def moduleAcyclic : ObjectProperty (ModuleHomotopyCategory A) :=
  fun M => ∀ n : ℤ, IsZero ((homotopyModuleCohomology A n).obj M)

instance moduleAcyclic_isoClosed : (moduleAcyclic A).IsClosedUnderIsomorphisms where
  of_iso e hM n := (hM n).of_iso ((homotopyModuleCohomology A n).mapIso e.symm)

instance moduleAcyclic_shift : (moduleAcyclic A).IsStableUnderShift ℤ :=
  ⟨fun n => ⟨by
    rintro ⟨M⟩ hM j
    let eK := (homotopyModuleCohomology A j).mapIso
      (((toModuleHomotopy A).commShiftIso n).symm.app M)
    let eR : (homotopyModuleCohomology A j).obj
        ((toModuleHomotopy A).obj (shiftModule M n)) ≅
      (homotopyModuleCohomology A (n + j)).obj ((toModuleHomotopy A).obj M) :=
      (Functor.shiftIso
        (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0)
        n j (n + j) rfl).app M.X
    exact (hM (n + j)).of_iso (eK ≪≫ eR)⟩⟩

instance moduleAcyclic_triangulated : (moduleAcyclic A).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n =>
    (homotopyModuleCohomology A n).map_isZero (isZero_zero _)⟩
  toIsStableUnderShift := moduleAcyclic_shift A
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ n =>
    ((homotopyModuleCohomology A n).map_distinguished_exact T hT).isZero_of_both_zeros
      ((h₁ n).eq_of_src _ _) ((h₃ n).eq_of_tgt _ _))

theorem homotopyQuasiIsomorphisms_eq_acyclic_trW :
    homotopyQuasiIsomorphisms A = (moduleAcyclic A).trW := by
  ext X Y f
  rcases X with ⟨M⟩
  rcases Y with ⟨N⟩
  obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
  have hT : (moduleAcyclic A).trW ((toModuleHomotopy A).map f) ↔
      moduleAcyclic A ((toModuleHomotopy A).obj (moduleCone f)) :=
    (moduleAcyclic A).trW_iff_of_distinguished
      (homotopyStandardTriangle f) (moduleStandardTriangle_distinguished f)
  rw [hT, toModuleHomotopy_mem_quasiIso_iff]
  calc
    QuasiIso f.hom ↔ HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ)
        ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f.hom) :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff f.hom).symm
    _ ↔ (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).trW
        ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f.hom) := by
      rw [HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W]
    _ ↔ HomotopyCategory.subcategoryAcyclic (ModuleCat R)
        ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj
          (CochainComplex.mappingCone f.hom)) :=
      (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).trW_iff_of_distinguished
        (CochainComplex.mappingCone.triangleh f.hom)
          (HomotopyCategory.mappingCone_triangleh_distinguished f.hom)
    _ ↔ moduleAcyclic A ((toModuleHomotopy A).obj (moduleCone f)) := by
      rw [HomotopyCategory.mem_subcategoryAcyclic_iff]
      exact forall_congr' (fun n => (homotopyCohomologyComparison A (moduleCone f) n).isZero_iff.symm)

end DGAlgebra

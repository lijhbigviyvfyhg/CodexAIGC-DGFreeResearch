import MaoLuDGSupport.ModuleHomCone
import MaoLuDGSupport.ModuleHomCovariantShift
import DGAlgebra.ModuleHomShiftNaturality
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-! The cone comparison respects the connecting morphism with the native triangle sign. -/

universe u
open CategoryTheory CategoryTheory.Pretriangulated HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

theorem complexConeTriangle_mor3_f {K L : Complex.{u, u} R} (f : K ⟶ L) (q : ℤ) :
    (mappingCone.triangle f).mor₃.f q = -(mappingCone.fst f).val.v q (q + 1) rfl := by
  change ((-(mappingCone.fst f).val).rightShift 1 0 (zero_add 1)).v q q (add_zero q) = _
  rw [cochain_rightShift_v', Cochain.neg_v]

theorem complexConeTriangle_neg_mor3_f {K L : Complex.{u, u} R} (f : K ⟶ L) (q : ℤ) :
    (-(mappingCone.triangle f).mor₃).f q = (mappingCone.fst f).val.v q (q + 1) rfl := by
  change -(mappingCone.triangle f).mor₃.f q = _
  rw [complexConeTriangle_mor3_f, neg_neg]

variable {A : Algebra R} (M : LeftModule A) {N P : LeftModule A}

theorem moduleHomConeMap_proj (f : N ⟶ P) :
    moduleHomConeMap M f ≫ moduleHomPostcomp M (moduleConeProj f) =
      (-(mappingCone.triangle (moduleHomPostcomp M f)).mor₃) ≫
        (moduleHomRightShiftIso M N 1).hom := by
  ext q x
  apply Subtype.ext
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (((moduleHomPostcomp M (moduleConeProj f)).f q)
    ((moduleHomConeMap M f).f q x)).val =
      (((moduleHomRightShiftIso M N 1).hom.f q)
        ((-(mappingCone.triangle (moduleHomPostcomp M f)).mor₃).f q x)).val
  rw [moduleHomPostcomp_f_val, moduleHomRightShiftIso_hom_f]
  rw [complexConeTriangle_neg_mor3_f, moduleHomConeMap_f_apply]
  let α := (mappingCone.fst (moduleHomPostcomp M f)).val.v q (q + 1) rfl x
  let β := (mappingCone.snd (moduleHomPostcomp M f)).v q q (add_zero q) x
  change (moduleConeLiftCochain f α β rfl).val.comp
      (Cochain.ofHom (coneProjectionUnderlying f)) (add_zero q) = α.val.rightShift 1 q rfl
  rw [coneProjectionUnderlying_cochain, ← cochain_comp_rightShift _ _ rfl 1 0 q (zero_add 1) rfl]
  exact congrArg (fun z : aLinearCochains M N (q + 1) => z.val.rightShift 1 q rfl)
    (moduleConeLiftCochain_fst f α β rfl)

def moduleHomStandardTriangle (f : N ⟶ P) : Triangle (Complex.{u, u} R) :=
  Triangle.mk (moduleHomPostcomp M f) (moduleHomPostcomp M (moduleConeInr f))
    ((-moduleHomPostcomp M (moduleConeProj f)) ≫ (moduleHomRightShiftIso M N 1).inv)

theorem moduleHomConeMap_triangle_mor3 (f : N ⟶ P) :
    moduleHomConeMap M f ≫ (moduleHomStandardTriangle M f).mor₃ =
      (mappingCone.triangle (moduleHomPostcomp M f)).mor₃ := by
  change moduleHomConeMap M f ≫
    ((-moduleHomPostcomp M (moduleConeProj f)) ≫ (moduleHomRightShiftIso M N 1).inv) = _
  calc
    _ = (-(moduleHomConeMap M f ≫ moduleHomPostcomp M (moduleConeProj f))) ≫
        (moduleHomRightShiftIso M N 1).inv := by
          simp only [Category.assoc, Preadditive.comp_neg, Preadditive.neg_comp]
    _ = _ := by
      rw [moduleHomConeMap_proj]
      simp only [Category.assoc, Preadditive.neg_comp, Iso.hom_inv_id, Category.comp_id, neg_neg]

def moduleHomStandardTriangleIso (f : N ⟶ P) :
    mappingCone.triangle (moduleHomPostcomp M f) ≅ moduleHomStandardTriangle M f :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (moduleHomConeIso M f)
    (by simp [moduleHomStandardTriangle])
    (by simpa [moduleHomStandardTriangle, moduleHomConeIso] using moduleHomConeMap_inr M f)
    (by
      change (mappingCone.triangle (moduleHomPostcomp M f)).mor₃ ≫
        (CategoryTheory.shiftFunctor (Complex.{u, u} R) (1 : ℤ)).map (𝟙 _) =
          moduleHomConeMap M f ≫ (moduleHomStandardTriangle M f).mor₃
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact (moduleHomConeMap_triangle_mor3 M f).symm)

end DGAlgebra

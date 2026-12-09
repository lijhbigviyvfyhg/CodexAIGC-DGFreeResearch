import DGAlgebra.ModuleConeShift

/-! Standard DG-module triangles are preserved by integer shifts. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
open CategoryTheory.Pretriangulated

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

set_option maxHeartbeats 1200000 in
def moduleStandardTriangleShiftIso (f : M ⟶ N) (n : ℤ) :
    (Triangle.shiftFunctor (LeftModule A) n).obj (moduleStandardTriangle f) ≅
      moduleStandardTriangle (moduleShiftStrictMap A f n) := by
  refine Triangle.isoMk
    ((Triangle.shiftFunctor (LeftModule A) n).obj (moduleStandardTriangle f))
    (moduleStandardTriangle (moduleShiftStrictMap A f n))
    (Iso.refl (shiftModule M n)) (n.negOnePow • Iso.refl (shiftModule N n))
    (moduleConeShiftIso f n) ?_ ?_ ?_
  · change (n.negOnePow • f⟦n⟧') ≫ (n.negOnePow • 𝟙 _) =
      𝟙 _ ≫ moduleShiftStrictMap A f n
    simp only [Units.smul_def, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul, Int.units_coe_mul_self, one_smul, moduleShiftStrictMap_eq]
    exact Category.comp_id _
  · apply Mod_.hom_ext
    change (forgetModule A).map ((n.negOnePow • (moduleConeInr f)⟦n⟧') ≫
      (moduleConeShiftIso f n).hom) = (forgetModule A).map
        (((n.negOnePow : ℤ) • 𝟙 (shiftModule N n)) ≫
          moduleConeInr (moduleShiftStrictMap A f n))
    simp only [Units.smul_def]
    rw [Functor.map_comp, Functor.map_comp, Functor.map_zsmul,
      Functor.map_zsmul, forgetModule_map_shift, CategoryTheory.Functor.map_id]
    change ((n.negOnePow : ℤ) • (mappingCone.inr f.hom)⟦n⟧') ≫
      (moduleConeShiftIso f n).hom.hom =
        ((n.negOnePow : ℤ) • 𝟙 (N.X⟦n⟧)) ≫ mappingCone.inr (f.hom⟦n⟧')
    rw [moduleConeShiftIso_hom_hom]
    have h := (mappingCone.shiftTriangleIso f.hom n).hom.comm₂
    simpa only [Units.smul_def] using h
  · apply Mod_.hom_ext
    have h := (mappingCone.shiftTriangleIso f.hom n).hom.comm₃
    change (n.negOnePow • ((mappingCone.triangle f.hom).mor₃⟦n⟧' ≫
      (shiftFunctorComm (Complex.{u, u} R) 1 n).hom.app M.X)) ≫
        (CategoryTheory.shiftFunctor (Complex.{u, u} R) (1 : ℤ)).map (𝟙 _) =
          (mappingCone.shiftIso f.hom n).hom ≫
            (mappingCone.triangle (moduleShiftStrictMap A f n).hom).mor₃ at h
    rw [mappingCone_triangle_mor₃_eq f,
      mappingCone_triangle_mor₃_eq (moduleShiftStrictMap A f n)] at h
    change (forgetModule A).map
      ((n.negOnePow • ((moduleConeProj f)⟦n⟧' ≫
        (shiftFunctorComm (LeftModule A) 1 n).hom.app M)) ≫
          (CategoryTheory.shiftFunctor (LeftModule A) (1 : ℤ)).map (𝟙 _)) =
        (forgetModule A).map ((moduleConeShiftIso f n).hom ≫
          moduleConeProj (moduleShiftStrictMap A f n))
    simp only [Units.smul_def, Functor.map_comp, Functor.map_zsmul, forgetModule_map_shift,
      CategoryTheory.Functor.map_id, forgetModule_map_shiftComm]
    change ((n.negOnePow : ℤ) • ((coneProjectionUnderlying f)⟦n⟧' ≫
      (shiftFunctorComm (Complex.{u, u} R) 1 n).hom.app M.X)) =
        (moduleConeShiftIso f n).hom.hom ≫ coneProjectionUnderlying (moduleShiftStrictMap A f n)
    rw [moduleConeShiftIso_hom_hom]
    simpa only [Units.smul_def, Functor.map_neg, smul_neg, Preadditive.neg_comp,
      Preadditive.comp_neg, neg_inj, CategoryTheory.Functor.map_id, Category.comp_id] using h

end DGAlgebra


import MaoLuTensorSupport.ModuleDGFunctorCommShift
import MaoLuTensorSupport.ModuleConeTranslation
import MaoLuTensorSupport.ModuleDGFunctorConeIso
import MaoLuDGSupport.ModuleDGFunctorLinear
import MaoLuDGSupport.ModuleHomConeTriangle
import MaoLuDGSupport.SignCommShift
import DGAlgebra.ModuleStandardTriangle

universe u
open CategoryTheory CategoryTheory.Pretriangulated HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A)

theorem coneHom_proj {M N : LeftModule A} (f : M ⟶ N) :
    F.coneHom f ≫ F.toFunctor.map (moduleConeProj f) ≫ F.shiftHom M 1 =
      -(mappingCone.triangle (F.toFunctor.map f)).mor₃ := by
  have hs := congrArg (F.mapCochain (moduleCone f) M 1) (moduleConeProj_translationInv f)
  simp only [F.map_comp, F.map_ofHom] at hs
  apply HomologicalComplex.Hom.ext
  funext p
  have hv := Cochain.congr_v hs p (p + 1) rfl
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] at hv
  have hc := Cochain.congr_v (F.coneHom_fst f) p (p + 1) rfl
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] at hc
  change (F.coneHom f).f p ≫ (F.toFunctor.map (moduleConeProj f)).f p ≫ (F.shiftHom M 1).f p = _
  rw [F.shiftHom_f, complexConeTriangle_neg_mor3_f]
  rw [hv]
  exact hc

def standardTriangle {M N : LeftModule A} (f : M ⟶ N) : Triangle (Complex.{u, u} R) :=
  Triangle.mk (F.toFunctor.map f) (F.toFunctor.map (moduleConeInr f))
    ((-F.toFunctor.map (moduleConeProj f)) ≫ F.shiftHom M 1)

theorem coneHom_triangle_mor3 {M N : LeftModule A} (f : M ⟶ N) :
    F.coneHom f ≫ (F.standardTriangle f).mor₃ = (mappingCone.triangle (F.toFunctor.map f)).mor₃ := by
  change F.coneHom f ≫ ((-F.toFunctor.map (moduleConeProj f)) ≫ F.shiftHom M 1) = _
  calc
    _ = -(F.coneHom f ≫ F.toFunctor.map (moduleConeProj f) ≫ F.shiftHom M 1) := by
      simp only [Preadditive.comp_neg, Preadditive.neg_comp]
    _ = _ := by rw [F.coneHom_proj, neg_neg]

def standardTriangleIso {M N : LeftModule A} (f : M ⟶ N) :
    mappingCone.triangle (F.toFunctor.map f) ≅ F.standardTriangle f :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (F.coneIso f)
    (by
      change F.toFunctor.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.toFunctor.map f
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (by
      change mappingCone.inr (F.toFunctor.map f) ≫ F.coneHom f =
        𝟙 _ ≫ F.toFunctor.map (moduleConeInr f)
      rw [Category.id_comp]
      exact mappingCone.inr_desc _ _ _ (F.coneInl_differential f))
    (by
      change (mappingCone.triangle (F.toFunctor.map f)).mor₃ ≫
        (CategoryTheory.shiftFunctor (Complex.{u, u} R) (1 : ℤ)).map (𝟙 _) =
          F.coneHom f ≫ (F.standardTriangle f).mor₃
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact (F.coneHom_triangle_mor3 f).symm)

def signedCommShift : F.toFunctor.CommShift ℤ := by
  letI := F.commShift
  exact signTwistCommShift F.toFunctor

set_option maxHeartbeats 1200000 in
def signedMapTriangleIso {M N : LeftModule A} (f : M ⟶ N) :
    letI := F.signedCommShift
    F.toFunctor.mapTriangle.obj (moduleStandardTriangle f) ≅ F.standardTriangle f := by
  letI := F.signedCommShift
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · change F.toFunctor.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.toFunctor.map f
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change F.toFunctor.map (moduleConeInr f) ≫ 𝟙 _ = 𝟙 _ ≫ F.toFunctor.map (moduleConeInr f)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (F.toFunctor.map (moduleConeProj f) ≫
      (signIso 1 (F.shiftNatIso 1)).hom.app M) ≫
        (CategoryTheory.shiftFunctor (Complex.{u, u} R) (1 : ℤ)).map (𝟙 _) =
      𝟙 _ ≫ ((-F.toFunctor.map (moduleConeProj f)) ≫ F.shiftHom M 1)
    simp only [signIso, Int.negOnePow_one, Units.neg_smul, one_smul,
      CategoryTheory.Functor.map_id, Category.id_comp]
    change F.toFunctor.map (moduleConeProj f) ≫ (-F.shiftHom M 1) =
      (-F.toFunctor.map (moduleConeProj f)) ≫ F.shiftHom M 1
    rw [Preadditive.comp_neg, Preadditive.neg_comp]

end DGAlgebra.ModuleDGFunctor

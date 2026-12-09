import MaoLuScalarSupport.ModuleEnrichedCategory
import MaoLuScalarSupport.ComplexClosedPrecomp

universe u
open CategoryTheory MonoidalCategory MonoidalClosed
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleEnrichedHomWhiskerRight {M M' : LeftModule A} (f : M' ⟶ M) (N : LeftModule A) :
    eHomWhiskerRight (Complex.{u,u} R) f N = moduleHomPrecomp f N := by
  apply (cancel_mono (moduleHomComplexInclusion M' N)).1
  change ((λ_ (moduleHomComplex M N)).inv ≫ moduleEnrichedHomEquiv M' M f ▷ _ ≫
    moduleEnrichedComposition M' M N) ≫ _ = _
  rw [Category.assoc, Category.assoc, moduleEnrichedComposition_inclusion]
  simp only [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
    moduleEnrichedHomEquiv_inclusion]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  have hc : MonoidalClosed.curry' f.hom ▷ linearHomComplex M.X N.X ≫
      MonoidalClosed.comp M'.X M.X N.X =
      (λ_ (linearHomComplex M.X N.X)).hom ≫ linearHomPrecomp f.hom N.X := by
    simpa only [complexClosed_precomp] using
      (MonoidalClosed.curry'_whiskerRight_comp (Z := N.X) f.hom)
  rw [hc, Iso.inv_hom_id_assoc, moduleHomComplexInclusion_precomp]

theorem moduleEnrichedHomWhiskerLeft (M : LeftModule A) {N N' : LeftModule A} (g : N ⟶ N') :
    eHomWhiskerLeft (Complex.{u,u} R) M g = moduleHomPostcomp M g := by
  apply (cancel_mono (moduleHomComplexInclusion M N')).1
  change ((ρ_ (moduleHomComplex M N)).inv ≫ _ ◁ moduleEnrichedHomEquiv N N' g ≫
    moduleEnrichedComposition M N N') ≫ _ = _
  rw [Category.assoc, Category.assoc, moduleEnrichedComposition_inclusion]
  simp only [tensorHom_def', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    moduleEnrichedHomEquiv_inclusion]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  have hc : linearHomComplex M.X N.X ◁ MonoidalClosed.curry' g.hom ≫
      MonoidalClosed.comp M.X N.X N'.X =
      (ρ_ (linearHomComplex M.X N.X)).hom ≫ linearHomPostcomp M.X g.hom :=
    MonoidalClosed.whiskerLeft_curry'_comp (X := M.X) g.hom
  rw [hc, Iso.inv_hom_id_assoc]
  exact (moduleHomComplexInclusion_postcomp M g).symm

def moduleEnrichedHomFunctorIso (A : Algebra R) :
    eHomFunctor (Complex.{u,u} R) (LeftModule A) ≅ moduleHomFunctor A :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro N N' g
      simp only [eHomFunctor_obj_map, Iso.refl_hom, Category.comp_id, Category.id_comp]
      exact moduleEnrichedHomWhiskerLeft M.unop g))
    (by
      intro M M' f
      apply NatTrans.ext
      funext N
      change eHomWhiskerRight (Complex.{u,u} R) f.unop N ≫ 𝟙 _ =
        𝟙 _ ≫ moduleHomPrecomp f.unop N
      rw [Category.comp_id, Category.id_comp, moduleEnrichedHomWhiskerRight])

end DGAlgebra

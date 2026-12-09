import MaoLuDGSupport.InternalModuleTensorHom
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

universe u v
open CategoryTheory MonoidalCategory MonoidalClosed Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  {B A : Mon_ C} (M : Bimod B A) [Closed M.X]

def tensorHomCoforkEquiv (N : Mod_ C A.X) (K : C) :
    (coequalizer (M.actRight ▷ N.X) ((α_ M.X A.X N.X).hom ≫ M.X ◁ γ[A.X,N.X]) ⟶ K) ≃
      (N ⟶ tensorHomModule M K) where
  toFun f := Mod_.Hom.mk' (curry (coequalizer.π _ _ ≫ f)) (by
    apply (tensorHomLinear_iff_balanced M N _).2
    rw [uncurry_curry]
    simp only [← Category.assoc, coequalizer.condition])
  invFun f := coequalizer.desc (uncurry f.hom)
    (by
      simpa only [Category.assoc] using
        (tensorHomLinear_iff_balanced M N f.hom).1
          (IsMod_Hom.smul_hom (A := A.X) (f := f.hom)))
  left_inv f := by
    apply coequalizer.hom_ext
    change coequalizer.π _ _ ≫ coequalizer.desc
      (uncurry (curry (coequalizer.π _ _ ≫ f))) _ = coequalizer.π _ _ ≫ f
    rw [coequalizer.π_desc, uncurry_curry]
  right_inv f := by
    apply Mod_.hom_ext
    change curry (coequalizer.π _ _ ≫ coequalizer.desc (uncurry f.hom) _) = f.hom
    rw [coequalizer.π_desc, curry_uncurry]

theorem tensorHomCoforkEquiv_naturality_right (N : Mod_ C A.X) {K L : C}
    (f : coequalizer (M.actRight ▷ N.X) ((α_ M.X A.X N.X).hom ≫ M.X ◁ γ[A.X,N.X]) ⟶ K)
    (g : K ⟶ L) :
    tensorHomCoforkEquiv M N L (f ≫ g) =
      tensorHomCoforkEquiv M N K f ≫ (tensorHomModuleFunctor M).map g := by
  apply Mod_.hom_ext
  change curry (coequalizer.π _ _ ≫ (f ≫ g)) =
    curry (coequalizer.π _ _ ≫ f) ≫ (ihom M.X).map g
  rw [← Category.assoc, curry_natural_right]

theorem tensorHomCoforkEquiv_naturality_left_symm {N' N : Mod_ C A.X} (K : C)
    (f : N' ⟶ N) (g : N ⟶ tensorHomModule M K) :
    coequalizer.π _ _ ≫ (tensorHomCoforkEquiv M N' K).symm (f ≫ g) =
      M.X ◁ f.hom ≫ coequalizer.π _ _ ≫ (tensorHomCoforkEquiv M N K).symm g := by
  change coequalizer.π _ _ ≫ coequalizer.desc (uncurry (f.hom ≫ g.hom)) _ =
    M.X ◁ f.hom ≫ coequalizer.π _ _ ≫ coequalizer.desc (uncurry g.hom) _
  rw [coequalizer.π_desc, coequalizer.π_desc, uncurry_natural_left]

end DGAlgebra.InternalModule



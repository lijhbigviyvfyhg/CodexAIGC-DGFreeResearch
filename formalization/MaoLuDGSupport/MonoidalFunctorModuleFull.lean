import MaoLuDGSupport.MonoidalFunctorModule

open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] (A : Mon_ C)
open Functor.LaxMonoidal

instance mapMonoidal_faithful [F.Faithful] : (mapMonoidal F A).Faithful where
  map_injective := by
    intro M N f g h
    apply Mod_.hom_ext
    apply F.map_injective
    exact congrArg (fun q : (mapMonoidal F A).obj M ⟶ (mapMonoidal F A).obj N => q.hom) h

instance mapMonoidal_full [F.Full] [F.Faithful] : (mapMonoidal F A).Full where
  map_surjective := by
    intro M N f
    obtain ⟨g, hg⟩ := F.map_surjective f.hom
    refine ⟨Mod_.Hom.mk' g ?_, ?_⟩
    · apply F.map_injective
      apply (cancel_epi (Functor.LaxMonoidal.μ F A.X M.X)).1
      have h := IsMod_Hom.smul_hom (A := (F.mapMon.obj A).X) (f := f.hom)
      change (Functor.LaxMonoidal.μ F A.X M.X ≫ F.map γ[A.X,M.X]) ≫ f.hom =
        (F.obj A.X ◁ f.hom) ≫ (Functor.LaxMonoidal.μ F A.X N.X ≫ F.map γ[A.X,N.X]) at h
      rw [← hg] at h
      simpa only [Category.assoc, μ_natural_right_assoc, ← F.map_comp] using h
    · apply Mod_.hom_ext
      exact hg

end DGAlgebra.InternalModule

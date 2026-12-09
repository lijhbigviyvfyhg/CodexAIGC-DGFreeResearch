import Mathlib.CategoryTheory.Localization.Predicate

/-! Naturality of localization factorization for an entire family of functors. -/

open CategoryTheory

noncomputable section

namespace DGAlgebra

variable {B C D E : Type*} [Category B] [Category C] [Category D] [Category E]

def localizationFamilyFactors (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (F : B ⥤ W.FunctorsInverting E) :
    (F ⋙ (Localization.functorEquivalence L W E).inverse) ⋙
        (Functor.whiskeringLeft C D E).obj L ≅
      F ⋙ ObjectProperty.ι (fun G : C ⥤ E => W.IsInvertedBy G) :=
  NatIso.ofComponents (fun b =>
    (ObjectProperty.ι (fun G : C ⥤ E => W.IsInvertedBy G)).mapIso
      ((Localization.functorEquivalence L W E).counitIso.app (F.obj b))) (by
        intro b b' f
        simpa only [Functor.map_comp] using
          congrArg ((ObjectProperty.ι (fun G : C ⥤ E => W.IsInvertedBy G)).map)
            ((Localization.functorEquivalence L W E).counitIso.hom.naturality (F.map f)))

end DGAlgebra

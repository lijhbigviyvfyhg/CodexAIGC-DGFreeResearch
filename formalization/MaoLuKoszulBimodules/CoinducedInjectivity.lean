import MaoLuKoszulBimodules.PaperCoinduced

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex MaoLuDG MaoLuResolution MaoLuExt DGAlgebra
noncomputable section

theorem fieldModule_injective {k : Type} [Field k] (M : ModuleCat.{0} k) :
    CategoryTheory.Injective M where
  factors g f _ := by
    obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective f.hom
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp inferInstance))
    refine ⟨ModuleCat.ofHom (g.hom.comp r),?_⟩
    apply ModuleCat.hom_ext
    change g.hom.comp (r.comp f.hom)=g.hom
    rw [hr]
    rfl

theorem coinduced_injective {k E : Type} [Field k] [CommRing E] [Algebra k E]
    (M : ModuleCat.{0} k) :
    CategoryTheory.Injective ((ModuleCat.coextendScalars (algebraMap k E)).obj M) := by
  letI := fieldModule_injective M
  exact CategoryTheory.Injective.injective_of_adjoint
    (ModuleCat.restrictCoextendScalarsAdj (algebraMap k E)) M

theorem paperExtComponent1_injective {k : Type} [Field k] (q : ℤ) :
    CategoryTheory.Injective ((paperExtComplex1 k).X q) :=
  CategoryTheory.Injective.of_iso (paperExtComponentIso1 q).symm
    (coinduced_injective (ModuleCat.of k (zAlgPiece k q)))

theorem paperExtComponent2_injective {k : Type} [Field k] (q : ℤ) :
    CategoryTheory.Injective ((paperExtComplex2 k).X q) :=
  CategoryTheory.Injective.of_iso (paperExtComponentIso2 q).symm
    (coinduced_injective (ModuleCat.of k (zAlgPiece k q)))

end
end MaoLuKoszulBimodules

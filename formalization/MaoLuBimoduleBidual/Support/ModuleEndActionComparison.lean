import MaoLuBimoduleBidual.Support.ModuleEndActionBimodule

/-! The actual right action and its endomorphism representation are inverse constructions. -/

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A C : Algebra R}

theorem moduleEndActionBimodule_rightActionCurry (M : LeftModule A) (κ : C ⟶ moduleEndAlgebra M) :
    bimoduleRightActionCurry (moduleEndActionBimodule M κ) = κ.hom := by
  change moduleTensorCurry (moduleTensorUncurry κ.hom) = κ.hom
  exact moduleTensorCurry_uncurry κ.hom

def moduleEndActionBimoduleIso (P : Bimod A C) :
    moduleEndActionBimodule (InternalBimodule.toLeftModule P) (bimoduleRightActionEndHom P) ≅ P :=
  Bimod.isoOfIso (Iso.refl _) (by
    change P.actLeft ≫ 𝟙 _ = (A.X ◁ 𝟙 _) ≫ P.actLeft
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]) (by
    change (moduleTensorUncurry (moduleTensorCurry (InternalBimodule.rightActionHom P))).hom ≫ 𝟙 _ =
      (𝟙 P.X ▷ C.X) ≫ P.actRight
    rw [moduleTensorUncurry_curry, Category.comp_id, id_whiskerRight, Category.id_comp]
    rfl)

end DGAlgebra

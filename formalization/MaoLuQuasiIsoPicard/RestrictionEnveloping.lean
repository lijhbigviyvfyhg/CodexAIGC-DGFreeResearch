import MaoLuQuasiIsoPicard.Graphs

namespace MaoLuQuasiIsoPicard
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open MaoLuBimod
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B C : DGAlgebra.Algebra R}

theorem envelopingAction_restrictLeft (f : A ⟶ B) (M : Bimod B C) :
    envelopingAction (InternalBimodule.restrictLeftObj f M)=
      (MaoLuEnvelope.envelopingMap f (𝟙 C)).hom ▷ M.X ≫ envelopingAction M := by
  change (α_ A.X C.X M.X).hom ≫ A.X ◁ rightAsLeftAction M ≫ f.hom ▷ M.X ≫ M.actLeft=
    ((f.hom ⊗ₘ 𝟙 C.X) ▷ M.X) ≫ (α_ B.X C.X M.X).hom ≫ B.X ◁ rightAsLeftAction M ≫ M.actLeft
  rw [tensorHom_id,associator_naturality_left_assoc,←whisker_exchange_assoc]

def envelopingRestrictionIso (f : A ⟶ B) (M : Bimod B C) :
    toEnvelopingModule (InternalBimodule.restrictLeftObj f M) ≅
      (restrictScalars (MaoLuEnvelope.envelopingMap f (𝟙 C))).obj (toEnvelopingModule M) where
  hom := Mod_.Hom.mk' (𝟙 M.X) (by
    change envelopingAction (InternalBimodule.restrictLeftObj f M) ≫ 𝟙 M.X=
      (enveloping A C).X ◁ 𝟙 M.X ≫
        ((MaoLuEnvelope.envelopingMap f (𝟙 C)).hom ▷ M.X ≫ envelopingAction M)
    simp only [Category.comp_id,whiskerLeft_id,Category.id_comp]
    exact envelopingAction_restrictLeft f M)
  inv := Mod_.Hom.mk' (𝟙 M.X) (by
    change ((MaoLuEnvelope.envelopingMap f (𝟙 C)).hom ▷ M.X ≫ envelopingAction M) ≫ 𝟙 M.X=
      (enveloping A C).X ◁ 𝟙 M.X ≫ envelopingAction (InternalBimodule.restrictLeftObj f M)
    simp only [Category.comp_id,whiskerLeft_id,Category.id_comp]
    exact (envelopingAction_restrictLeft f M).symm)
  hom_inv_id := by apply Mod_.hom_ext; exact Category.id_comp (𝟙 M.X)
  inv_hom_id := by apply Mod_.hom_ext; exact Category.id_comp (𝟙 M.X)

def envelopingRestrictionNatIso (f : A ⟶ B) (C : DGAlgebra.Algebra R) :
    InternalBimodule.restrictLeft f ⋙ toEnvelopingFunctor A C ≅
      toEnvelopingFunctor B C ⋙ restrictScalars (MaoLuEnvelope.envelopingMap f (𝟙 C)) :=
  NatIso.ofComponents (envelopingRestrictionIso f) (by
    intro M N g
    apply Mod_.hom_ext
    change g.hom ≫ 𝟙 N.X=𝟙 M.X ≫ g.hom
    simp only [Category.comp_id,Category.id_comp])

end
end MaoLuQuasiIsoPicard

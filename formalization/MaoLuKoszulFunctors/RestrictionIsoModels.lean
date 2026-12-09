import MaoLuScalar.DerivedCounit

namespace MaoLuKoszulFunctors
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem restrictionRoundTripAction (e : A ≅ B) (P : LeftModule A) :
    actionMap ((restrictScalars e.hom).obj ((restrictScalars e.inv).obj P)) =
      actionMap P := by
  have he : e.hom.hom ≫ e.inv.hom = 𝟙 A.X := congrArg Mon_.Hom.hom e.hom_inv_id
  change (e.hom.hom ▷ P.X) ≫ ((e.inv.hom ▷ P.X) ≫ actionMap P) = _
  rw [← Category.assoc,← comp_whiskerRight,he,id_whiskerRight,Category.id_comp]

def restrictionRoundTripIso (e : A ≅ B) (P : LeftModule A) :
    (restrictScalars e.hom).obj ((restrictScalars e.inv).obj P) ≅ P where
  hom := Mod_.Hom.mk' (𝟙 P.X) (by
    change actionMap ((restrictScalars e.hom).obj ((restrictScalars e.inv).obj P)) ≫ 𝟙 _ =
      A.X ◁ 𝟙 P.X ≫ actionMap P
    rw [restrictionRoundTripAction,Category.comp_id,whiskerLeft_id,Category.id_comp])
  inv := Mod_.Hom.mk' (𝟙 P.X) (by
    change actionMap P ≫ 𝟙 _ = A.X ◁ 𝟙 P.X ≫
      actionMap ((restrictScalars e.hom).obj ((restrictScalars e.inv).obj P))
    rw [restrictionRoundTripAction,Category.comp_id,whiskerLeft_id,Category.id_comp])
  hom_inv_id := Mod_.hom_ext _ _ (Category.id_comp _)
  inv_hom_id := Mod_.hom_ext _ _ (Category.id_comp _)

def quasiIsoStrictDerivedFactors (f : A ⟶ B) (hf : QuasiIso f.hom) :
    toDerived B ⋙ (MaoLuScalar.quasiIsoStrictDerivedEquivalence f hf).functor ≅
      restrictScalars f ⋙ toDerived A :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (MaoLuScalar.strictRestrictionFactors f)
      (derivedEquivalence A).inverse ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (restrictScalars f) (derivedEquivalenceInverseFactors A)

end
end MaoLuKoszulFunctors

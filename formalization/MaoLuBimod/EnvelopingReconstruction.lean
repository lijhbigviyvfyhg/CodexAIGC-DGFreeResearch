import MaoLuBimod.EnvelopingInverse

namespace MaoLuBimod
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 1500000

theorem enveloping_action_reconstruct {A B : DGAlgebra.Algebra R}
    (M : DGAlgebra.LeftModule (enveloping A B)) :
    DGAlgebra.actionMap M=(α_ A.X B.X M.X).hom ≫
      A.X ◁ DGAlgebra.actionMap (rightRestrictionOp M) ≫ DGAlgebra.actionMap (leftRestriction M) := by
  apply tensor3_hom_ext (K:=A.X) (L:=B.X) (N:=M.X)
  intro i j k q h a b m
  change (DGAlgebra.actionMap M).f q
      (tmul (A.X ⊗ B.X) M.X (i+j) k q h (tmul A.X B.X i j (i+j) rfl a b) m)=
    (DGAlgebra.actionMap (leftRestriction M)).f q
      ((A.X ◁ DGAlgebra.actionMap (rightRestrictionOp M)).f q
        ((α_ A.X B.X M.X).hom.f q
          (tmul (A.X ⊗ B.X) M.X (i+j) k q h (tmul A.X B.X i j (i+j) rfl a b) m)))
  rw [tmul_assoc_hom']
  have ht : (A.X ◁ DGAlgebra.actionMap (rightRestrictionOp M)).f q
      (tmul A.X (B.X ⊗ M.X) i (j+k) q (by omega) a (tmul B.X M.X j k (j+k) rfl b m))=
    tmul A.X M.X i (j+k) q (by omega) a
      ((DGAlgebra.actionMap (rightRestrictionOp M)).f (j+k) (tmul B.X M.X j k (j+k) rfl b m)) :=
    tmul_whiskerLeft A.X
      (show B.X ⊗ M.X ⟶ M.X from DGAlgebra.actionMap (rightRestrictionOp M))
      i (j+k) q (by omega) a (tmul B.X M.X j k (j+k) rfl b m)
  rw [ht]
  change leftElem (DGAlgebra.InternalModule.toBimodObj (enveloping A B) M)
      (i+j) k q h (tmul A.X B.X i j (i+j) rfl a b) m=
    leftElem (DGAlgebra.InternalModule.toBimodObj A (leftRestriction M)) i (j+k) q (by omega) a
      (leftElem (DGAlgebra.InternalModule.toBimodObj (opposite B) (rightRestrictionOp M)) j k (j+k) rfl b m)
  simp only [leftRestriction,rightRestrictionOp,restrictElem]
  rw [← envelopingLeftRight_tmul A B i j (i+j) rfl a b]
  exact leftElem_assoc' (DGAlgebra.InternalModule.toBimodObj (enveloping A B) M)
    i j k (i+j) (j+k) q rfl rfl h
    ((envelopingLeftMap A B).hom.f i a) ((envelopingRightMap A B).hom.f j b) m

theorem to_from_action {A B : DGAlgebra.Algebra R}
    (M : DGAlgebra.LeftModule (enveloping A B)) :
    DGAlgebra.actionMap (toEnvelopingModule (fromEnvelopingBimod M))=DGAlgebra.actionMap M := by
  change (α_ A.X B.X M.X).hom ≫ A.X ◁
    (braidMap B.X M.X ≫ (braidMap M.X B.X ≫ DGAlgebra.actionMap (rightRestrictionOp M))) ≫
      DGAlgebra.actionMap (leftRestriction M)=_
  rw [← Category.assoc (braidMap B.X M.X),braidMap_involutive,Category.id_comp]
  exact (enveloping_action_reconstruct M).symm

def toFromIso {A B : DGAlgebra.Algebra R} (M : DGAlgebra.LeftModule (enveloping A B)) :
    toEnvelopingModule (fromEnvelopingBimod M) ≅ M where
  hom := Mod_.Hom.mk' (𝟙 M.X) (by
    change DGAlgebra.actionMap (toEnvelopingModule (fromEnvelopingBimod M)) ≫ 𝟙 M.X=
      (enveloping A B).X ◁ 𝟙 M.X ≫ DGAlgebra.actionMap M
    exact (Category.comp_id _).trans ((to_from_action M).trans (by
      rw [whiskerLeft_id,Category.id_comp])))
  inv := Mod_.Hom.mk' (𝟙 M.X) (by
    change DGAlgebra.actionMap M ≫ 𝟙 M.X=(enveloping A B).X ◁ 𝟙 M.X ≫
      DGAlgebra.actionMap (toEnvelopingModule (fromEnvelopingBimod M))
    exact (Category.comp_id _).trans ((to_from_action M).symm.trans (by
      rw [whiskerLeft_id,Category.id_comp])))
  hom_inv_id := Mod_.hom_ext _ _ (Category.id_comp _)
  inv_hom_id := Mod_.hom_ext _ _ (Category.id_comp _)

/-- The actual equivalence between DG bimodules and modules over their signed enveloping algebra. -/
def envelopingEquivalence (A B : DGAlgebra.Algebra R) :
    Bimod A B ≌ DGAlgebra.LeftModule (enveloping A B) where
  functor := toEnvelopingFunctor A B
  inverse := fromEnvelopingFunctor A B
  unitIso := NatIso.ofComponents (fun M => (fromToIso M).symm) (by
    intro M N f
    apply Bimod.hom_ext
    change f.hom ≫ 𝟙 N.X=𝟙 M.X ≫ f.hom
    rw [Category.comp_id,Category.id_comp])
  counitIso := NatIso.ofComponents toFromIso (by
    intro M N f
    apply Mod_.hom_ext
    change f.hom ≫ 𝟙 N.X=𝟙 M.X ≫ f.hom
    rw [Category.comp_id,Category.id_comp])

end
end MaoLuBimod

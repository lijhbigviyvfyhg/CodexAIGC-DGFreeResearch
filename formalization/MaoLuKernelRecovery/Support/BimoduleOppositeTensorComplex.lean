import MaoLuKernelRecovery.Support.BimoduleOppositeEnveloping
import MaoLuKernelRecovery.Support.BalancedTensorBraiding
import MaoLuTensorAction.Support.BimoduleTensorModule

/-! The braiding descends to the actual balanced tensor with both actions reversed. -/

universe u v w
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra

theorem balanced_flip_condition_reverse {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [SymmetricCategory V] {P A Q T : V}
    (a : P ⊗ A ⟶ P) (b : A ⊗ Q ⟶ Q) (k : Q ⊗ P ⟶ T)
    (h : (((β_ Q A).hom ≫ b) ▷ P) ≫ k =
      (α_ Q A P).hom ≫ Q ◁ ((β_ A P).hom ≫ a) ≫ k) :
    (a ▷ Q) ≫ (β_ P Q).hom ≫ k =
      (α_ P A Q).hom ≫ P ◁ b ≫ (β_ P Q).hom ≫ k := by
  have h' := balanced_flip_condition ((β_ Q A).hom ≫ b) ((β_ A P).hom ≫ a) k h
  simpa only [Category.assoc, SymmetricCategory.symmetry_assoc] using h'

variable {R : Type u} [CommRing R] {B A C : Algebra R}

def bimoduleOppositeTensorHom (P : Bimod B A) (Q : Bimod A C) :
    (((bimoduleOppositeFunctor A C).obj Q).tensorBimod
      ((bimoduleOppositeFunctor B A).obj P)).X ⟶ (P.tensorBimod Q).X :=
  coequalizer.desc ((β_ Q.X P.X).hom ≫ bimoduleTensorπ P (InternalBimodule.toLeftModule Q)) (by
    change (((bimoduleOppositeFunctor A C).obj Q).actRight ▷ P.X) ≫
        ((β_ Q.X P.X).hom ≫ bimoduleTensorπ P (InternalBimodule.toLeftModule Q)) =
      (α_ Q.X A.X P.X).hom ≫ Q.X ◁ ((bimoduleOppositeFunctor B A).obj P).actLeft ≫
        ((β_ Q.X P.X).hom ≫ bimoduleTensorπ P (InternalBimodule.toLeftModule Q))
    rw [bimoduleOppositeFunctor_actRight, bimoduleOppositeFunctor_actLeft]
    exact balanced_flip_condition P.actRight Q.actLeft
      (bimoduleTensorπ P (InternalBimodule.toLeftModule Q))
      (bimoduleTensor_balanced P (InternalBimodule.toLeftModule Q)))

@[reassoc]
theorem bimoduleOppositeTensorHom_π (P : Bimod B A) (Q : Bimod A C) :
    bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
        (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P)) ≫
      bimoduleOppositeTensorHom P Q =
        (β_ Q.X P.X).hom ≫ bimoduleTensorπ P (InternalBimodule.toLeftModule Q) :=
  coequalizer.π_desc _ _

def bimoduleOppositeTensorInv (P : Bimod B A) (Q : Bimod A C) :
    (P.tensorBimod Q).X ⟶ (((bimoduleOppositeFunctor A C).obj Q).tensorBimod
      ((bimoduleOppositeFunctor B A).obj P)).X :=
  coequalizer.desc ((β_ P.X Q.X).hom ≫
    bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
      (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P))) (by
    have h : (((β_ Q.X A.X).hom ≫ Q.actLeft) ▷ P.X) ≫
        bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
          (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P)) =
      (α_ Q.X A.X P.X).hom ≫ Q.X ◁ ((β_ A.X P.X).hom ≫ P.actRight) ≫
        bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
          (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P)) := by
      have h' := bimoduleTensor_balanced ((bimoduleOppositeFunctor A C).obj Q)
        (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P))
      change (((bimoduleOppositeFunctor A C).obj Q).actRight ▷ P.X) ≫
          bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
            (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P)) =
        (α_ Q.X A.X P.X).hom ≫ Q.X ◁ ((bimoduleOppositeFunctor B A).obj P).actLeft ≫
          bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
            (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P)) at h'
      rw [bimoduleOppositeFunctor_actRight, bimoduleOppositeFunctor_actLeft] at h'
      exact h'
    simpa only [Category.assoc] using balanced_flip_condition_reverse P.actRight Q.actLeft _ h)

@[reassoc]
theorem bimoduleOppositeTensorInv_π (P : Bimod B A) (Q : Bimod A C) :
    bimoduleTensorπ P (InternalBimodule.toLeftModule Q) ≫ bimoduleOppositeTensorInv P Q =
      (β_ P.X Q.X).hom ≫ bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
        (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P)) :=
  coequalizer.π_desc _ _

def bimoduleOppositeTensorComplexIso (P : Bimod B A) (Q : Bimod A C) :
    (P.tensorBimod Q).X ≅ (((bimoduleOppositeFunctor A C).obj Q).tensorBimod
      ((bimoduleOppositeFunctor B A).obj P)).X where
  hom := bimoduleOppositeTensorInv P Q
  inv := bimoduleOppositeTensorHom P Q
  hom_inv_id := by
    apply coequalizer.hom_ext
    change bimoduleTensorπ P (InternalBimodule.toLeftModule Q) ≫
      (bimoduleOppositeTensorInv P Q ≫ bimoduleOppositeTensorHom P Q) =
        bimoduleTensorπ P (InternalBimodule.toLeftModule Q) ≫ 𝟙 _
    rw [← Category.assoc, bimoduleOppositeTensorInv_π P Q, Category.assoc,
      bimoduleOppositeTensorHom_π P Q, ← Category.assoc, SymmetricCategory.symmetry]
    exact (Category.id_comp (bimoduleTensorπ P (InternalBimodule.toLeftModule Q))).trans
      (Category.comp_id (bimoduleTensorπ P (InternalBimodule.toLeftModule Q))).symm
  inv_hom_id := by
    apply coequalizer.hom_ext
    change bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
      (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P)) ≫
        (bimoduleOppositeTensorHom P Q ≫ bimoduleOppositeTensorInv P Q) =
      bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
        (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P)) ≫ 𝟙 _
    rw [← Category.assoc, bimoduleOppositeTensorHom_π P Q, Category.assoc,
      bimoduleOppositeTensorInv_π P Q, ← Category.assoc, SymmetricCategory.symmetry]
    exact (Category.id_comp (bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
      (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P)))).trans
      (Category.comp_id (bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
        (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P)))).symm

end DGAlgebra

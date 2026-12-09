import MaoLuBimoduleBidual.Support.BimoduleEnveloping
import MaoLuKoszulEvaluation.Support.ModuleRestrictionDGFunctor
import MaoLuBimoduleBidual.Support.BimoduleEnvelopingCochains
import MaoLuKernelRecovery.Support.TensorMonoidInclusionNaturality

/-! Swapping both bimodule actions through the actual Koszul enveloping algebra. -/

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def bimoduleOppositeEnvelopingIso (B A : Algebra R) :
    envelopingAlgebra (oppositeAlgebra A) (oppositeAlgebra B) ≅ envelopingAlgebra B A :=
  tensorIso (Iso.refl (oppositeAlgebra A)) (oppositeAlgebraTwiceIso B) ≪≫
    (β_ (oppositeAlgebra A) B)

def bimoduleOppositeDGFunctor (B A : Algebra R) :
    ModuleDGFunctorToModule (envelopingAlgebra B A)
      (envelopingAlgebra (oppositeAlgebra A) (oppositeAlgebra B)) :=
  restrictScalarsDGFunctor (bimoduleOppositeEnvelopingIso B A).hom

theorem bimoduleOppositeEnvelopingIso_left_inclusion (B A : Algebra R) :
    InternalModule.tensorMonoidLeft (oppositeAlgebra A) (oppositeAlgebra (oppositeAlgebra B)) ≫
        (bimoduleOppositeEnvelopingIso B A).hom =
      InternalModule.tensorMonoidRight B (oppositeAlgebra A) := by
  rw [bimoduleOppositeEnvelopingIso, Iso.trans_hom, tensorIso_hom, ← Category.assoc,
    InternalModule.tensorMonoidLeft_naturality, Iso.refl_hom, Category.id_comp,
    InternalModule.tensorMonoidLeft_braiding]

theorem bimoduleOppositeEnvelopingIso_right_inclusion (B A : Algebra R) :
    InternalModule.tensorMonoidRight (oppositeAlgebra A) (oppositeAlgebra (oppositeAlgebra B)) ≫
        (bimoduleOppositeEnvelopingIso B A).hom =
      (oppositeAlgebraTwiceIso B).hom ≫ InternalModule.tensorMonoidLeft B (oppositeAlgebra A) := by
  rw [bimoduleOppositeEnvelopingIso, Iso.trans_hom, tensorIso_hom, ← Category.assoc,
    InternalModule.tensorMonoidRight_naturality, Category.assoc,
    InternalModule.tensorMonoidRight_braiding]

def bimoduleOppositeFunctor (B A : Algebra R) :
    Bimod B A ⥤ Bimod (oppositeAlgebra A) (oppositeAlgebra B) :=
  (bimoduleEnvelopingEquivalence B A).functor ⋙ (bimoduleOppositeDGFunctor B A).toFunctor ⋙
    (bimoduleEnvelopingEquivalence (oppositeAlgebra A) (oppositeAlgebra B)).inverse

theorem bimoduleOppositeFunctor_obj_X (B A : Algebra R) (P : Bimod B A) :
    ((bimoduleOppositeFunctor B A).obj P).X = P.X := rfl

theorem bimoduleOppositeFunctor_map_hom (B A : Algebra R) {P Q : Bimod B A} (f : P ⟶ Q) :
    ((bimoduleOppositeFunctor B A).map f).hom = f.hom := rfl

theorem bimoduleOppositeFunctor_actLeft (B A : Algebra R) (P : Bimod B A) :
    ((bimoduleOppositeFunctor B A).obj P).actLeft =
      actionMap (InternalBimodule.toOppositeLeftModule P) := by
  change (InternalModule.tensorMonoidLeft (oppositeAlgebra A) (oppositeAlgebra (oppositeAlgebra B))).hom ▷ P.X ≫
    ((bimoduleOppositeEnvelopingIso B A).hom.hom ▷ P.X ≫
      actionMap (InternalBimodule.envelopingModule P)) = _
  rw [← Category.assoc, ← comp_whiskerRight]
  have h := congrArg Mon_.Hom.hom (bimoduleOppositeEnvelopingIso_left_inclusion B A)
  change (InternalModule.tensorMonoidLeft (oppositeAlgebra A) (oppositeAlgebra (oppositeAlgebra B))).hom ≫
    (bimoduleOppositeEnvelopingIso B A).hom.hom =
      (InternalModule.tensorMonoidRight B (oppositeAlgebra A)).hom at h
  rw [h]
  exact bimoduleEnveloping_restrictRight_action P

theorem bimoduleOppositeFunctor_restrictRight_action (B A : Algebra R) (P : Bimod B A) :
    actionMap (InternalModule.tensorRestrictRight (oppositeAlgebra A)
      (oppositeAlgebra (oppositeAlgebra B))
      ((bimoduleOppositeDGFunctor B A).toFunctor.obj (InternalBimodule.envelopingModule P))) = P.actLeft := by
  change (InternalModule.tensorMonoidRight (oppositeAlgebra A) (oppositeAlgebra (oppositeAlgebra B))).hom ▷ P.X ≫
    ((bimoduleOppositeEnvelopingIso B A).hom.hom ▷ P.X ≫
      actionMap (InternalBimodule.envelopingModule P)) = _
  rw [← Category.assoc, ← comp_whiskerRight]
  have h := congrArg Mon_.Hom.hom (bimoduleOppositeEnvelopingIso_right_inclusion B A)
  change (InternalModule.tensorMonoidRight (oppositeAlgebra A) (oppositeAlgebra (oppositeAlgebra B))).hom ≫
    (bimoduleOppositeEnvelopingIso B A).hom.hom =
      𝟙 B.X ≫ (InternalModule.tensorMonoidLeft B (oppositeAlgebra A)).hom at h
  rw [Category.id_comp] at h
  rw [h]
  exact bimoduleEnveloping_restrictLeft_action P

theorem bimoduleOppositeFunctor_actRight (B A : Algebra R) (P : Bimod B A) :
    ((bimoduleOppositeFunctor B A).obj P).actRight = (β_ P.X B.X).hom ≫ P.actLeft := by
  change (β_ P.X B.X).hom ≫ actionMap
    (InternalModule.tensorRestrictRight (oppositeAlgebra A) (oppositeAlgebra (oppositeAlgebra B))
      ((bimoduleOppositeDGFunctor B A).toFunctor.obj (InternalBimodule.envelopingModule P))) = _
  rw [bimoduleOppositeFunctor_restrictRight_action]

end DGAlgebra

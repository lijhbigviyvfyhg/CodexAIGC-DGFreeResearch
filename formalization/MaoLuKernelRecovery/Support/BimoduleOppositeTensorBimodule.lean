import MaoLuKernelRecovery.Support.BimoduleOppositeTensorComplex
import MaoLuKernelRecovery.Support.BalancedTensorBraidingAction

/-! The tensor flip is an isomorphism of genuine bimodules, respecting both extra actions. -/

universe u
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A C : Algebra R}

theorem bimoduleOppositeTensorHom_left (P : Bimod B A) (Q : Bimod A C) :
    (((bimoduleOppositeFunctor A C).obj Q).tensorBimod
      ((bimoduleOppositeFunctor B A).obj P)).actLeft ≫ bimoduleOppositeTensorHom P Q =
    (C.X ◁ bimoduleOppositeTensorHom P Q) ≫
      ((bimoduleOppositeFunctor B C).obj (P.tensorBimod Q)).actLeft := by
  rw [bimoduleOppositeFunctor_actLeft]
  let πo := bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
    (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P))
  apply (cancel_epi ((tensorLeft C.X).map πo)).1
  change (C.X ◁ πo) ≫
      (((bimoduleOppositeFunctor A C).obj Q).tensorBimod
        ((bimoduleOppositeFunctor B A).obj P)).actLeft ≫ bimoduleOppositeTensorHom P Q =
    (C.X ◁ πo) ≫ C.X ◁ bimoduleOppositeTensorHom P Q ≫
      (β_ C.X (P.tensorBimod Q).X).hom ≫ (P.tensorBimod Q).actRight
  apply tensorFlip_left_equivariance
    (bimoduleTensorπ P (InternalBimodule.toLeftModule Q)) πo (bimoduleOppositeTensorHom P Q)
    _ (P.tensorBimod Q).actRight Q.actRight
  · exact bimoduleOppositeTensorHom_π P Q
  · have h : (C.X ◁ πo) ≫
        (((bimoduleOppositeFunctor A C).obj Q).tensorBimod
          ((bimoduleOppositeFunctor B A).obj P)).actLeft =
      (α_ C.X Q.X P.X).inv ≫
        ((bimoduleOppositeFunctor A C).obj Q).actLeft ▷ P.X ≫ πo :=
      Bimod.TensorBimod.whiskerLeft_π_actLeft
        ((bimoduleOppositeFunctor A C).obj Q) ((bimoduleOppositeFunctor B A).obj P)
    exact h.trans (congrArg (fun z : C.X ⊗ Q.X ⟶ Q.X =>
      (α_ C.X Q.X P.X).inv ≫ (z ▷ P.X) ≫ πo) (bimoduleOppositeFunctor_actLeft A C Q))
  · exact Bimod.TensorBimod.π_tensor_id_actRight P Q

theorem bimoduleOppositeTensorHom_right (P : Bimod B A) (Q : Bimod A C) :
    (((bimoduleOppositeFunctor A C).obj Q).tensorBimod
      ((bimoduleOppositeFunctor B A).obj P)).actRight ≫ bimoduleOppositeTensorHom P Q =
    (bimoduleOppositeTensorHom P Q ▷ B.X) ≫
      ((bimoduleOppositeFunctor B C).obj (P.tensorBimod Q)).actRight := by
  rw [bimoduleOppositeFunctor_actRight]
  let πo := bimoduleTensorπ ((bimoduleOppositeFunctor A C).obj Q)
    (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor B A).obj P))
  apply (cancel_epi ((tensorRight B.X).map πo)).1
  change (πo ▷ B.X) ≫
      (((bimoduleOppositeFunctor A C).obj Q).tensorBimod
        ((bimoduleOppositeFunctor B A).obj P)).actRight ≫ bimoduleOppositeTensorHom P Q =
    (πo ▷ B.X) ≫ (bimoduleOppositeTensorHom P Q ▷ B.X) ≫
      (β_ (P.tensorBimod Q).X B.X).hom ≫ (P.tensorBimod Q).actLeft
  apply tensorFlip_right_equivariance
    (bimoduleTensorπ P (InternalBimodule.toLeftModule Q)) πo (bimoduleOppositeTensorHom P Q)
    _ (P.tensorBimod Q).actLeft P.actLeft
  · exact bimoduleOppositeTensorHom_π P Q
  · have h : (πo ▷ B.X) ≫
        (((bimoduleOppositeFunctor A C).obj Q).tensorBimod
          ((bimoduleOppositeFunctor B A).obj P)).actRight =
      (α_ Q.X P.X B.X).hom ≫
        Q.X ◁ ((bimoduleOppositeFunctor B A).obj P).actRight ≫ πo :=
      Bimod.TensorBimod.π_tensor_id_actRight
        ((bimoduleOppositeFunctor A C).obj Q) ((bimoduleOppositeFunctor B A).obj P)
    exact h.trans (congrArg (fun z : P.X ⊗ B.X ⟶ P.X =>
      (α_ Q.X P.X B.X).hom ≫ Q.X ◁ z ≫ πo) (bimoduleOppositeFunctor_actRight B A P))
  · exact Bimod.TensorBimod.whiskerLeft_π_actLeft P Q

def bimoduleOppositeTensorIso (P : Bimod B A) (Q : Bimod A C) :
    ((bimoduleOppositeFunctor A C).obj Q).tensorBimod ((bimoduleOppositeFunctor B A).obj P) ≅
      (bimoduleOppositeFunctor B C).obj (P.tensorBimod Q) :=
  Bimod.isoOfIso (bimoduleOppositeTensorComplexIso P Q).symm
    (bimoduleOppositeTensorHom_left P Q) (bimoduleOppositeTensorHom_right P Q)

end DGAlgebra

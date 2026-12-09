import MaoLuTensorAction.Support.DerivedBimoduleTensorBifunctor
import MaoLuTensorAction.Support.AdjunctionConjugateLinear

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def derivedBimoduleHomBifunctor (B A : Algebra R) :
    (Bimod B A)ᵒᵖ ⥤ HomotopyDerived B ⥤ HomotopyDerived A where
  obj P := derivedBimoduleHom P.unop
  map {P Q} f := conjugateEquiv (derivedBimoduleAdjunction P.unop) (derivedBimoduleAdjunction Q.unop)
    ((derivedBimoduleTensorBifunctor B A).map f.unop)
  map_id P := by
    dsimp only [Opposite.unop_op, unop_id]
    rw [(derivedBimoduleTensorBifunctor B A).map_id]
    exact conjugateEquiv_id (derivedBimoduleAdjunction P.unop)
  map_comp {P Q S} f g := by
    dsimp only [unop_comp]
    rw [(derivedBimoduleTensorBifunctor B A).map_comp]
    exact (conjugateEquiv_comp (derivedBimoduleAdjunction P.unop) (derivedBimoduleAdjunction Q.unop)
      (derivedBimoduleAdjunction S.unop) ((derivedBimoduleTensorBifunctor B A).map f.unop)
      ((derivedBimoduleTensorBifunctor B A).map g.unop)).symm

theorem derivedBimoduleHomLinearEquiv_naturality_left (P : Bimod B A)
    {X X' : HomotopyDerived A} (f : X' ⟶ X) (Y : HomotopyDerived B)
    (g : (derivedBimoduleTensor P).obj X ⟶ Y) :
    derivedBimoduleHomLinearEquiv P X' Y ((derivedBimoduleTensor P).map f ≫ g) =
      f ≫ derivedBimoduleHomLinearEquiv P X Y g :=
  (derivedBimoduleAdjunction P).homEquiv_naturality_left f g

theorem derivedBimoduleHomLinearEquiv_naturality_right (P : Bimod B A)
    (X : HomotopyDerived A) {Y Y' : HomotopyDerived B}
    (f : (derivedBimoduleTensor P).obj X ⟶ Y) (g : Y ⟶ Y') :
    derivedBimoduleHomLinearEquiv P X Y' (f ≫ g) =
      derivedBimoduleHomLinearEquiv P X Y f ≫ (derivedBimoduleHom P).map g :=
  (derivedBimoduleAdjunction P).homEquiv_naturality_right f g

theorem derivedBimoduleHomLinearEquiv_naturality_bimodule {P Q : Bimod B A}
    (f : P ⟶ Q) (X : HomotopyDerived A) (Y : HomotopyDerived B)
    (g : (derivedBimoduleTensor Q).obj X ⟶ Y) :
    derivedBimoduleHomLinearEquiv P X Y ((derivedBimoduleTensorNatTrans f).app X ≫ g) =
      derivedBimoduleHomLinearEquiv Q X Y g ≫ ((derivedBimoduleHomBifunctor B A).map f.op).app Y := by
  let α := derivedBimoduleTensorNatTrans f
  let β := conjugateEquiv (derivedBimoduleAdjunction Q) (derivedBimoduleAdjunction P) α
  change (derivedBimoduleAdjunction P).homEquiv X Y (α.app X ≫ g) =
    (derivedBimoduleAdjunction Q).homEquiv X Y g ≫ β.app Y
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  rw [β.naturality g]
  simp only [← Category.assoc]
  dsimp only [β]
  rw [unit_conjugateEquiv]

theorem derivedBimoduleHomBifunctor_map_isIso {P Q : Bimod B A} (f : P ⟶ Q)
    (hf : QuasiIso f.hom) :
    IsIso ((derivedBimoduleHomBifunctor B A).map f.op) := by
  change IsIso (conjugateEquiv (derivedBimoduleAdjunction Q) (derivedBimoduleAdjunction P)
    (derivedBimoduleTensorNatTrans f))
  letI := derivedBimoduleTensorNatTrans_isIso f hf
  infer_instance

end DGAlgebra

import MaoLuTensorAction.Support.BimoduleTensorHomotopyBifunctor
import MaoLuTensorAction.Support.DerivedBimoduleFlat

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def derivedBimoduleTensorNatTrans {P Q : Bimod B A} (f : P ⟶ Q) :
    derivedBimoduleTensor P ⟶ derivedBimoduleTensor Q :=
  Functor.whiskerLeft (projectiveDerivedSection A)
    (Functor.whiskerRight (bimoduleTensorHomotopyNatTrans f) (homotopyToDerived B))

def derivedBimoduleTensorBifunctor (B A : Algebra R) :
    Bimod B A ⥤ HomotopyDerived A ⥤ HomotopyDerived B where
  obj := derivedBimoduleTensor
  map := derivedBimoduleTensorNatTrans
  map_id P := by
    apply NatTrans.ext
    funext M
    change (homotopyToDerived B).map ((bimoduleTensorHomotopyNatTrans (𝟙 P)).app _) = 𝟙 _
    rw [bimoduleTensorHomotopyNatTrans_id]
    exact (homotopyToDerived B).map_id _
  map_comp f g := by
    apply NatTrans.ext
    funext M
    change (homotopyToDerived B).map ((bimoduleTensorHomotopyNatTrans (f ≫ g)).app _) = _
    rw [bimoduleTensorHomotopyNatTrans_comp]
    exact (homotopyToDerived B).map_comp _ _

theorem bimoduleTensorMap_hom {P Q : Bimod B A} (f : P ⟶ Q) (M : LeftModule A) :
    (bimoduleTensorMap f M).hom =
      relativeTensorMap (InternalBimodule.forgetLeft.map f) (𝟙 M) := by
  apply relativeTensor_hom_ext (bimoduleRightModule P) M
  change bimoduleTensorπ P M ≫ (bimoduleTensorMap f M).hom =
    relativeTensorπ (bimoduleRightModule P) M ≫
      relativeTensorMap (InternalBimodule.forgetLeft.map f) (𝟙 M)
  rw [bimoduleTensorπ_bimoduleTensorMap, relativeTensorπ_map]
  change f.hom ▷ M.X ≫ bimoduleTensorπ Q M =
    (f.hom ⊗ₘ 𝟙 M.X) ≫ relativeTensorπ (bimoduleRightModule Q) M
  rw [tensorHom_id]
  rfl

theorem bimoduleTensorMap_quasiIso_of_flat {P Q : Bimod B A} (f : P ⟶ Q)
    (hf : QuasiIso f.hom) (M : LeftModule A) (hM : IsKFlat M) :
    IsQuasiIso (bimoduleTensorMap f M) := by
  change QuasiIso (bimoduleTensorMap f M).hom
  rw [bimoduleTensorMap_hom]
  letI := HasDerivedCategory.standard (ModuleCat.{u} R)
  exact relativeTensorMap_quasiIso_of_left_flat (InternalBimodule.forgetLeft.map f) (𝟙 M)
    hf (by change QuasiIso (𝟙 M.X); infer_instance) hM hM

theorem derivedBimoduleTensorNatTrans_app_isIso {P Q : Bimod B A} (f : P ⟶ Q)
    (hf : QuasiIso f.hom) (X : HomotopyDerived A) :
    IsIso ((derivedBimoduleTensorNatTrans f).app X) := by
  change IsIso ((strictToHomotopyDerived B).map
    (bimoduleTensorMap f ((projectiveDerivedSection A).obj X).as))
  apply (strictToHomotopyDerived_map_isIso_iff B _).2
  apply bimoduleTensorMap_quasiIso_of_flat f hf
  exact isKProjective_isKFlat _ ((isKProjective_iff _).2 (projectiveDerivedSection_projective A X))

theorem derivedBimoduleTensorNatTrans_isIso {P Q : Bimod B A} (f : P ⟶ Q)
    (hf : QuasiIso f.hom) : IsIso (derivedBimoduleTensorNatTrans f) := by
  letI := derivedBimoduleTensorNatTrans_app_isIso f hf
  exact NatIso.isIso_of_isIso_app _

def derivedBimoduleTensorQuasiIso {P Q : Bimod B A} (f : P ⟶ Q)
    (hf : QuasiIso f.hom) : derivedBimoduleTensor P ≅ derivedBimoduleTensor Q := by
  letI := derivedBimoduleTensorNatTrans_isIso f hf
  exact asIso (derivedBimoduleTensorNatTrans f)

end DGAlgebra

import MaoLuTensorAction.Support.ModuleDGNatTrans
import MaoLuTensorAction.Support.RelativeTensorCochainNaturality
import MaoLuTensorAction.Support.DerivedBimoduleHomBifunctor
import MaoLuTensorAction.Support.AdjunctionConjugateShift
import MaoLuTensorAction.Support.BimoduleTriangulated

universe u
open CategoryTheory
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleTensorDGNatTrans {P Q : Bimod B A} (f : P ⟶ Q) :
    ModuleDGNatTrans (bimoduleTensorDGFunctor P) (bimoduleTensorDGFunctor Q) where
  toNatTrans := bimoduleTensorModuleNatTrans f
  naturality {M N n} g := by
    apply Subtype.ext
    change (bimoduleTensorCochainLinearMap P M N n g).val.comp
        (Cochain.ofHom (bimoduleTensorMap f N).hom) (add_zero n) =
      (Cochain.ofHom (bimoduleTensorMap f M).hom).comp
        (bimoduleTensorCochainLinearMap Q M N n g).val (zero_add n)
    rw [bimoduleTensorCochainLinearMap_val, bimoduleTensorCochainLinearMap_val,
      bimoduleTensorMap_hom, bimoduleTensorMap_hom]
    exact (relativeTensorLeftCochain_naturality (InternalBimodule.forgetLeft.map f) g).symm

instance bimoduleTensorHomotopyNatTrans_commShift {P Q : Bimod B A} (f : P ⟶ Q) :
    NatTrans.CommShift (bimoduleTensorHomotopyNatTrans f) ℤ :=
  inferInstanceAs (NatTrans.CommShift (bimoduleTensorDGNatTrans f).toHomotopy ℤ)

instance derivedBimoduleTensorNatTrans_commShift {P Q : Bimod B A} (f : P ⟶ Q) :
    NatTrans.CommShift (derivedBimoduleTensorNatTrans f) ℤ :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft (projectiveDerivedSection A)
    (Functor.whiskerRight (bimoduleTensorHomotopyNatTrans f) (homotopyToDerived B))) ℤ)

instance derivedBimoduleHomBifunctor_obj_commShift (P : (Bimod B A)ᵒᵖ) :
    ((derivedBimoduleHomBifunctor B A).obj P).CommShift ℤ :=
  inferInstanceAs ((derivedBimoduleHom P.unop).CommShift ℤ)

instance derivedBimoduleHomBifunctor_map_commShift {P Q : Bimod B A} (f : P ⟶ Q) :
    NatTrans.CommShift ((derivedBimoduleHomBifunctor B A).map f.op) ℤ :=
  adjunctionConjugateEquiv_commShift (derivedBimoduleAdjunction Q) (derivedBimoduleAdjunction P)
    (derivedBimoduleTensorNatTrans f)

instance derivedBimoduleTensorQuasiIso_commShift {P Q : Bimod B A} (f : P ⟶ Q)
    (hf : QuasiIso f.hom) : NatTrans.CommShift (derivedBimoduleTensorQuasiIso f hf).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (derivedBimoduleTensorNatTrans f) ℤ)

def derivedBimoduleHomQuasiIso {P Q : Bimod B A} (f : P ⟶ Q)
    (hf : QuasiIso f.hom) : derivedBimoduleHom Q ≅ derivedBimoduleHom P := by
  letI := derivedBimoduleHomBifunctor_map_isIso f hf
  exact asIso ((derivedBimoduleHomBifunctor B A).map f.op)

instance derivedBimoduleHomQuasiIso_commShift {P Q : Bimod B A} (f : P ⟶ Q)
    (hf : QuasiIso f.hom) : NatTrans.CommShift (derivedBimoduleHomQuasiIso f hf).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift ((derivedBimoduleHomBifunctor B A).map f.op) ℤ)

end DGAlgebra

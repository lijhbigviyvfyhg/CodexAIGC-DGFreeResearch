import MaoLuFieldModels.SingleGradedMaps
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace MaoLuFieldModels
open CategoryTheory CategoryTheory.Limits Module
noncomputable section
variable {k : Type} [Field k]

abbrev gradedBasisIndex (V : GradedObject ℤ (ModuleCat.{0} k)) :=
  Σ i : ℤ, Module.Free.ChooseBasisIndex k (V i)

def gradedBasisFamily (V : GradedObject ℤ (ModuleCat.{0} k)) :
    gradedBasisIndex V→GradedObject ℤ (ModuleCat.{0} k) := fun s => gradedUnit s.1

def basisVectorMap (V : GradedObject ℤ (ModuleCat.{0} k)) (s : gradedBasisIndex V) :
    ModuleCat.of k k⟶V s.1 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k (V s.1) (Module.Free.chooseBasis k (V s.1) s.2))

theorem basisVectorMap_one (V : GradedObject ℤ (ModuleCat.{0} k)) (s : gradedBasisIndex V) :
    basisVectorMap V s (1 : k)=Module.Free.chooseBasis k (V s.1) s.2 := by
  change (1 : k) • Module.Free.chooseBasis k (V s.1) s.2=Module.Free.chooseBasis k (V s.1) s.2
  exact one_smul _ _

def gradedBasisι (V : GradedObject ℤ (ModuleCat.{0} k)) (s : gradedBasisIndex V) :
    gradedBasisFamily V s⟶V := gradedSingleMap s.1 (basisVectorMap V s)

def gradedBasisDesc (V : GradedObject ℤ (ModuleCat.{0} k))
    {W : GradedObject ℤ (ModuleCat.{0} k)} (g : ∀ s : gradedBasisIndex V, gradedBasisFamily V s⟶W) :
    V⟶W := fun i => ModuleCat.ofHom
      ((Module.Free.chooseBasis k (V i)).constr k
        (fun j => ((GradedObject.singleObjApplyIso i (ModuleCat.of k k)).inv≫g ⟨i,j⟩ i) (1 : k)))

theorem gradedBasisDesc_basis (V : GradedObject ℤ (ModuleCat.{0} k))
    {W : GradedObject ℤ (ModuleCat.{0} k)} (g : ∀ s : gradedBasisIndex V, gradedBasisFamily V s⟶W)
    (i : ℤ) (j : Module.Free.ChooseBasisIndex k (V i)) :
    gradedBasisDesc V g i (Module.Free.chooseBasis k (V i) j)=
      ((GradedObject.singleObjApplyIso i (ModuleCat.of k k)).inv≫g ⟨i,j⟩ i) (1 : k) := by
  exact (Module.Free.chooseBasis k (V i)).constr_basis k _ j

theorem gradedBasisι_desc (V : GradedObject ℤ (ModuleCat.{0} k))
    {W : GradedObject ℤ (ModuleCat.{0} k)} (g : ∀ s : gradedBasisIndex V, gradedBasisFamily V s⟶W)
    (s : gradedBasisIndex V) : gradedBasisι V s≫gradedBasisDesc V g=g s := by
  apply gradedUnit_hom_ext s.1
  apply (cancel_epi (GradedObject.singleObjApplyIso s.1 (ModuleCat.of k k)).inv).mp
  change (GradedObject.singleObjApplyIso s.1 (ModuleCat.of k k)).inv≫
    (gradedSingleMap s.1 (basisVectorMap V s) s.1≫gradedBasisDesc V g s.1)=_
  rw [←Category.assoc,gradedSingleMap_self]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change gradedBasisDesc V g s.1 (basisVectorMap V s (1 : k))=_
  rw [basisVectorMap_one]
  exact gradedBasisDesc_basis V g s.1 s.2

theorem gradedBasisDesc_unique (V : GradedObject ℤ (ModuleCat.{0} k))
    {W : GradedObject ℤ (ModuleCat.{0} k)} (g : ∀ s : gradedBasisIndex V, gradedBasisFamily V s⟶W)
    (m : V⟶W) (hm : ∀ s, gradedBasisι V s≫m=g s) : m=gradedBasisDesc V g := by
  funext i
  apply ModuleCat.hom_ext
  apply (Module.Free.chooseBasis k (V i)).ext
  intro j
  have hc : basisVectorMap V ⟨i,j⟩≫m i=
      (GradedObject.singleObjApplyIso i (ModuleCat.of k k)).inv≫g ⟨i,j⟩ i := by
    have he := congrArg (fun f : gradedBasisFamily V ⟨i,j⟩⟶W =>
      (GradedObject.singleObjApplyIso i (ModuleCat.of k k)).inv≫f i) (hm ⟨i,j⟩)
    change (GradedObject.singleObjApplyIso i (ModuleCat.of k k)).inv≫
      (gradedSingleMap i (basisVectorMap V ⟨i,j⟩) i≫m i)=_ at he
    rw [←Category.assoc,gradedSingleMap_self] at he
    exact he
  have he := congrArg (fun f : ModuleCat.of k k⟶W i => f (1 : k)) hc
  change m i (basisVectorMap V ⟨i,j⟩ (1 : k))=_ at he
  rw [basisVectorMap_one] at he
  exact he.trans (gradedBasisDesc_basis V g i j).symm

def gradedBasisCofan (V : GradedObject ℤ (ModuleCat.{0} k)) : Cofan (gradedBasisFamily V) :=
  Cofan.mk V (gradedBasisι V)

def gradedBasisCofanIsColimit (V : GradedObject ℤ (ModuleCat.{0} k)) : IsColimit (gradedBasisCofan V) :=
  mkCofanColimit _ (fun c => gradedBasisDesc V c.inj) (fun c s => gradedBasisι_desc V c.inj s)
    (fun c m hm => gradedBasisDesc_unique V c.inj m hm)

end
end MaoLuFieldModels

import MaoLuResidueOrbits.ActualOrbits

namespace MaoLuResidueOrbits
open CategoryTheory CategoryTheory.Limits DGAlgebra MaoLuDG MaoLuExt
open MaoLuDerivedObstruction MaoLuTiltingAction
noncomputable section
universe u v

theorem rigidShiftIndicesEq {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasShift C ℤ] (X : C) (hne : ¬ IsZero X)
    (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧))
    {n m : ℤ} (e : X⟦n⟧ ≅ X⟦m⟧) : n = m := by
  by_contra hnm
  have hdiff : m + -n ≠ 0 := by omega
  let v : X ≅ X⟦m + -n⟧ :=
    ((shiftFunctorCompIsoId C n (-n) (by omega)).app X).symm ≪≫
      (shiftFunctor C (-n)).mapIso e ≪≫ ((shiftFunctorAdd C m (-n)).app X).symm
  have hz : v.hom = 0 := (hrig (m + -n) hdiff).elim _ _
  have hid : 𝟙 X = 0 := by
    calc
      𝟙 X = v.hom ≫ v.inv := v.hom_inv_id.symm
      _ = 0 := by rw [hz, zero_comp]
  exact hne ((IsZero.iff_id_eq_zero X).2 hid)

variable (k : Type) [Field k]

theorem dpicOriginalResidueShiftUnique1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    ∃! n : ℤ, Nonempty (
      (dpicModuleEquivalence (dgAlgebra (data1 k)) x).functor.obj
        ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) ≅
      ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))⟦n⟧) := by
  obtain ⟨n,⟨e⟩⟩ := dpicOriginalResidueShift1 k x
  refine ⟨n,⟨e⟩,?_⟩
  intro m ⟨f⟩
  exact (rigidShiftIndicesEq _ (originalResidue1_not_isZero k)
    (originalResidue1_rigid k) (e.symm ≪≫ f)).symm

def dpicResidueShiftIndex1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) : ℤ :=
  Classical.choose (dpicOriginalResidueShift1 k x)

theorem dpicResidueShiftIndex1_spec (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    Nonempty (
      (dpicModuleEquivalence (dgAlgebra (data1 k)) x).functor.obj
        ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) ≅
      ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))⟦dpicResidueShiftIndex1 k x⟧) :=
  Classical.choose_spec (dpicOriginalResidueShift1 k x)

theorem dpicResidueShiftIndex1_eq (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) (n : ℤ)
    (h : Nonempty (
      (dpicModuleEquivalence (dgAlgebra (data1 k)) x).functor.obj
        ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) ≅
      ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))⟦n⟧)) :
    dpicResidueShiftIndex1 k x = n := by
  obtain ⟨e⟩ := dpicResidueShiftIndex1_spec k x
  obtain ⟨f⟩ := h
  exact rigidShiftIndicesEq _ (originalResidue1_not_isZero k)
    (originalResidue1_rigid k) (e.symm ≪≫ f)

theorem dpicOriginalResidueShiftUnique2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    ∃! n : ℤ, Nonempty (
      (dpicModuleEquivalence (dgAlgebra (data2 k)) x).functor.obj
        ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) ≅
      ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))⟦n⟧) := by
  obtain ⟨n,⟨e⟩⟩ := dpicOriginalResidueShift2 k x
  refine ⟨n,⟨e⟩,?_⟩
  intro m ⟨f⟩
  exact (rigidShiftIndicesEq _ (originalResidue2_not_isZero k)
    (originalResidue2_rigid k) (e.symm ≪≫ f)).symm

def dpicResidueShiftIndex2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) : ℤ :=
  Classical.choose (dpicOriginalResidueShift2 k x)

theorem dpicResidueShiftIndex2_spec (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    Nonempty (
      (dpicModuleEquivalence (dgAlgebra (data2 k)) x).functor.obj
        ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) ≅
      ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))⟦dpicResidueShiftIndex2 k x⟧) :=
  Classical.choose_spec (dpicOriginalResidueShift2 k x)

theorem dpicResidueShiftIndex2_eq (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) (n : ℤ)
    (h : Nonempty (
      (dpicModuleEquivalence (dgAlgebra (data2 k)) x).functor.obj
        ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) ≅
      ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))⟦n⟧)) :
    dpicResidueShiftIndex2 k x = n := by
  obtain ⟨e⟩ := dpicResidueShiftIndex2_spec k x
  obtain ⟨f⟩ := h
  exact rigidShiftIndicesEq _ (originalResidue2_not_isZero k)
    (originalResidue2_rigid k) (e.symm ≪≫ f)

end
end MaoLuResidueOrbits

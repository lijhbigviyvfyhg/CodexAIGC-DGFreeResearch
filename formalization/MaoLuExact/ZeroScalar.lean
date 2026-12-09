import MaoLuExact.Nonnegative

namespace MaoLuExact
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def ZeroScalar (A : DGAlgebra.Algebra R) : Prop := ∀ x : A.X.X 0, ∃ r : R, x=r • unitElem A

theorem mon_hom_unitElem {A B : DGAlgebra.Algebra R} (f : A ⟶ B) :
    f.hom.f 0 (unitElem A)=unitElem B := by
  have h := congrArg (fun g : 𝟙_ (DGAlgebra.Complex.{u,u} R) ⟶ B.X =>
    ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ≫ g.f 0) 1)
      (IsMon_Hom.one_hom f.hom)
  exact h

theorem enveloping_unit_tmul (A : DGAlgebra.Algebra R) :
    unitElem (enveloping A A)=tmul A.X A.X 0 0 0 (by omega) (unitElem A) (unitElem A) := by
  have h := envelopingLeftRight_tmul A A 0 0 0 (by omega) (unitElem A) (unitElem A)
  have hl := mon_hom_unitElem (envelopingLeftMap A A)
  have hr := mon_hom_unitElem (envelopingRightMap A A)
  rw [unitElem_opposite] at hr
  rw [hl,hr,mulElem_unit_left] at h
  exact h

theorem enveloping_zero_scalar (A : DGAlgebra.Algebra R) (hA : Nonnegative A.X)
    (hzero : ZeroScalar A) : ZeroScalar (enveloping A A) := by
  change ∀ x : (A.X ⊗ A.X).X 0, ∃ r : R, x=r • unitElem (enveloping A A)
  apply tensor_induction A.X A.X 0 (fun x => ∃ r : R, x=r • unitElem (enveloping A A))
  · exact ⟨0,(zero_smul _ _).symm⟩
  · intro x y hx hy
    obtain ⟨r,rfl⟩ := hx
    obtain ⟨s,rfl⟩ := hy
    exact ⟨r+s,(add_smul r s _).symm⟩
  · intro r x hx
    obtain ⟨s,rfl⟩ := hx
    exact ⟨r*s,(mul_smul r s _).symm⟩
  · intro i j h a b
    by_cases hi : i<0
    · refine ⟨0,?_⟩
      rw [hA i hi a,tmul_zero_left,zero_smul]
    by_cases hj : j<0
    · refine ⟨0,?_⟩
      rw [hA j hj b,tmul_zero_right,zero_smul]
    obtain rfl : i=0 := by omega
    obtain rfl : j=0 := by omega
    obtain ⟨r,hr⟩ := hzero a
    obtain ⟨s,hs⟩ := hzero b
    refine ⟨r*s,?_⟩
    rw [hr,hs,tmul_smul_left,tmul_smul_right,smul_smul,← enveloping_unit_tmul]

theorem paper_unitElem_val (R : Type) [CommRing R] (D : MaoLuDG.DGData R) :
    (unitElem (MaoLuExt.dgAlgebra D)).val=1 := by
  rw [unitElem,MaoLuExt.dg_algebraUnitComponent]
  change algebraMap R (MaoLuResolution.A R) 1=1
  exact map_one _

theorem paper_zero_scalar (R : Type) [CommRing R] (D : MaoLuDG.DGData R) :
    ZeroScalar (MaoLuExt.dgAlgebra D) := by
  intro x
  refine ⟨MaoLuDG.wordCoeff [] x.val,?_⟩
  apply Subtype.ext
  change x.val=MaoLuDG.wordCoeff [] x.val • (unitElem (MaoLuExt.dgAlgebra D)).val
  rw [paper_unitElem_val]
  exact (MaoLuDG.degree_zero_scalar x.property.1).trans (by simp [Algebra.smul_def])

end
end MaoLuExact

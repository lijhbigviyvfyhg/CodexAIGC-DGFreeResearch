import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

namespace MaoLuKoszulBimodules
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {C : Type*} [Category C] [Abelian C]
variable {M I : CochainComplex C ℤ} (f : M⟶I)

structure InjectiveNullStep (q : ℤ) where
  prev : M.X q⟶I.X (q-1)
  next : M.X (q+1)⟶I.X q
  comm : f.f q=M.d q (q+1)≫next+prev≫I.d (q-1) q

def injectiveNullBase (hM : M.Acyclic) (hI : Injective (I.X 0))
    (hneg : IsZero (I.X (-1))) : InjectiveNullStep f 0 := by
  letI := hI
  have he : (M.sc' (-1) 0 1).Exact :=
    (M.exactAt_iff' (-1) 0 1 (by simp) (by simp)).1 (hM 0)
  have hz : M.d (-1) 0≫f.f 0=0 := by
    rw [←f.comm]
    rw [hneg.eq_of_tgt (f.f (-1)) 0,zero_comp]
  exact ⟨0,he.descToInjective (f.f 0) hz,by
    rw [zero_comp,add_zero]
    exact (he.comp_descToInjective (f.f 0) hz).symm⟩

def injectiveNullSuccessor (hM : M.Acyclic) (q : ℤ)
    (hI : Injective (I.X (q+1))) (s : InjectiveNullStep f q) :
    InjectiveNullStep f (q+1) := by
  letI := hI
  have he : (M.sc' q (q+1) (q+1+1)).Exact :=
    (M.exactAt_iff' q (q+1) (q+1+1) (by simp) (by simp)).1 (hM (q+1))
  let p : M.X (q+1)⟶I.X ((q+1)-1) :=
    s.next≫eqToHom (by simp : I.X q=I.X ((q+1)-1))
  let g := f.f (q+1)-p≫I.d ((q+1)-1) (q+1)
  have hz : M.d q (q+1)≫g=0 := by
    dsimp [g,p]
    rw [Preadditive.comp_sub,←f.comm,s.comm,Preadditive.add_comp,
      Category.assoc,Category.assoc,I.d_comp_d,comp_zero,add_zero]
    simp only [Category.assoc]
    rw [I.eqToHom_comp_d (show (ComplexShape.up ℤ).Rel q (q+1) from rfl)
      (show (ComplexShape.up ℤ).Rel ((q+1)-1) (q+1) by change (q+1)-1+1=q+1; omega),sub_self]
  refine ⟨p,he.descToInjective g hz,?_⟩
  have hc := he.comp_descToInjective g hz
  change M.d (q+1) (q+1+1)≫he.descToInjective g hz=g at hc
  rw [hc]
  exact (sub_add_cancel (f.f (q+1)) (p≫I.d ((q+1)-1) (q+1))).symm

theorem injectiveNullSuccessor_prev (hM : M.Acyclic) (q : ℤ)
    (hI : Injective (I.X (q+1))) (s : InjectiveNullStep f q) :
    (injectiveNullSuccessor f hM q hI s).prev=
      s.next≫eqToHom (by simp : I.X q=I.X ((q+1)-1)) := by
  rfl

end
end MaoLuKoszulBimodules

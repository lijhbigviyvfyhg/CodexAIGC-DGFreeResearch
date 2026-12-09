import MaoLuKoszulBimodules.InjectiveNullStep

namespace MaoLuKoszulBimodules
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {C : Type*} [Category C] [Abelian C]
variable {M I : CochainComplex C ℤ} (f : M⟶I)
variable (hM : M.Acyclic) (hI : ∀ q, Injective (I.X q)) (hneg : IsZero (I.X (-1)))

def injectiveNullSteps : (n : ℕ)→InjectiveNullStep f (n : ℤ)
  | 0 => injectiveNullBase f hM (hI 0) hneg
  | n+1 => injectiveNullSuccessor f hM (n : ℤ) (hI ((n : ℤ)+1)) (injectiveNullSteps n)

theorem injectiveNullSteps_zero_comm :
    f.f 0=M.d 0 1≫(injectiveNullSteps f hM hI hneg 0).next := by
  have hc := (injectiveNullSteps f hM hI hneg 0).comm
  simpa only [injectiveNullSteps,injectiveNullBase,zero_comp,add_zero] using hc

theorem injectiveNullSteps_succ_comm (n : ℕ) :
    f.f ((n : ℤ)+1)=(M.d ((n : ℤ)+1) ((n : ℤ)+1+1)≫
      (injectiveNullSteps f hM hI hneg (n+1)).next : M.X ((n : ℤ)+1)⟶I.X ((n : ℤ)+1))+
      (injectiveNullSteps f hM hI hneg n).next≫I.d (n : ℤ) ((n : ℤ)+1) := by
  have hc := (injectiveNullSteps f hM hI hneg (n+1)).comm
  change f.f ((n : ℤ)+1)=(M.d ((n : ℤ)+1) ((n : ℤ)+1+1)≫
    (injectiveNullSteps f hM hI hneg (n+1)).next : M.X ((n : ℤ)+1)⟶I.X ((n : ℤ)+1))+
    ((injectiveNullSteps f hM hI hneg (n+1)).prev≫
      I.d (((n : ℤ)+1)-1) ((n : ℤ)+1) : M.X ((n : ℤ)+1)⟶I.X ((n : ℤ)+1)) at hc
  have hp : (injectiveNullSteps f hM hI hneg (n+1)).prev=
      (injectiveNullSteps f hM hI hneg n).next≫
        eqToHom (by simp : I.X (n : ℤ)=I.X (((n : ℤ)+1)-1)) := rfl
  rw [hp,Category.assoc,I.eqToHom_comp_d
    (show (ComplexShape.up ℤ).Rel (n : ℤ) ((n : ℤ)+1) from rfl)
    (show (ComplexShape.up ℤ).Rel (((n : ℤ)+1)-1) ((n : ℤ)+1) by
      change ((n : ℤ)+1)-1+1=(n : ℤ)+1; omega)] at hc
  exact hc

def injectiveNullNext : (q : ℤ)→(M.X (q+1)⟶I.X q)
  | .ofNat n => (injectiveNullSteps f hM hI hneg n).next
  | .negSucc _ => 0

theorem injectiveNullNext_nat (n : ℕ) :
    injectiveNullNext f hM hI hneg (n : ℤ)=
      (injectiveNullSteps f hM hI hneg n).next := rfl

theorem injectiveNullNext_neg {q : ℤ} (hq : q<0) :
    injectiveNullNext f hM hI hneg q=0 := by
  cases q with
  | ofNat n => exact (Int.not_lt_of_ge (Int.natCast_nonneg n) hq).elim
  | negSucc n => rfl

end
end MaoLuKoszulBimodules

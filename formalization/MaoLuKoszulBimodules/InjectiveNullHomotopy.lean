import MaoLuKoszulBimodules.InjectiveNullRecursion

namespace MaoLuKoszulBimodules
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {C : Type*} [Category C] [Abelian C]
variable {M I : CochainComplex C ℤ} (f : M⟶I)
variable (hM : M.Acyclic) (hI : ∀ q, Injective (I.X q)) (hneg : IsZero (I.X (-1)))

def injectiveNullHom (i j : ℤ) : M.X i⟶I.X j :=
  if h : j+1=i then eqToHom (congrArg M.X h.symm)≫injectiveNullNext f hM hI hneg j else 0

theorem injectiveNullHom_next (j : ℤ) :
    injectiveNullHom f hM hI hneg (j+1) j=injectiveNullNext f hM hI hneg j := by
  simp [injectiveNullHom]

theorem injectiveNullHom_neg (i j : ℤ) (hj : j<0) :
    injectiveNullHom f hM hI hneg i j=0 := by
  unfold injectiveNullHom
  split_ifs
  · rw [injectiveNullNext_neg f hM hI hneg hj,comp_zero]
  · rfl

/-- Maps from an acyclic complex into a complex of injectives vanishing below zero are null-homotopic. -/
def boundedBelowInjectiveNullHomotopy
    (hzero : ∀ q : ℤ, q<0→IsZero (I.X q)) : Homotopy f 0 where
  hom := injectiveNullHom f hM hI hneg
  zero i j hij := by
    change ¬j+1=i at hij
    exact dif_neg hij
  comm q := by
    cases q with
    | negSucc n => exact (hzero _ (by omega)).eq_of_tgt _ _
    | ofNat n =>
      cases n with
      | zero =>
        erw [dNext_eq (C := M) (D := I) _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
          prevD_eq (C := M) (D := I) _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)]
        erw [injectiveNullHom_next f hM hI hneg 0]
        simp only [injectiveNullHom_neg f hM hI hneg 0 (-1) (by decide),
          zero_comp,add_zero,HomologicalComplex.zero_f_apply]
        exact injectiveNullSteps_zero_comm f hM hI hneg
      | succ n =>
        erw [dNext_eq (C := M) (D := I) _ (show (ComplexShape.up ℤ).Rel ((n : ℤ)+1) ((n : ℤ)+1+1) from rfl),
          prevD_eq (C := M) (D := I) _ (show (ComplexShape.up ℤ).Rel (n : ℤ) ((n : ℤ)+1) from rfl)]
        simp only [injectiveNullHom_next,HomologicalComplex.zero_f_apply,add_zero]
        exact injectiveNullSteps_succ_comm f hM hI hneg n

end
end MaoLuKoszulBimodules

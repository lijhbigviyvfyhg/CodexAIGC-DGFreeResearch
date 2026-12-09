import MaoLuInvariants.Automorphisms
import MaoLuInvariants.Frobenius
import MaoLu41.IntegerProducts

namespace MaoLuInvariants
open MaoLuExt MaoLuDG MaoLu41
noncomputable section
variable (k : Type) [Field k]

/-- The group of all automorphisms of the actual Yoneda endomorphism algebra. -/
abbrev ExtAut1 := ExtZero (data1 k) ≃ₐ[k] ExtZero (data1 k)
abbrev ExtAut2 := ExtZero (data2 k) ≃ₐ[k] ExtZero (data2 k)

def extAut1 : G1 k ≃* ExtAut1 k :=
  (truncatedAut1 k).trans (AlgEquiv.autCongr (extPresentation1 k))

def extAut2 : G2 k ≃* ExtAut2 k :=
  (truncatedAut2 k).trans (AlgEquiv.autCongr (extPresentation2 k))

theorem extAut_not_mulEquiv [CharZero k] : ¬Nonempty (ExtAut1 k ≃* ExtAut2 k) := by
  rintro ⟨e⟩
  exact g1_not_mulEquiv_g2 ⟨(extAut1 k).trans (e.trans (extAut2 k).symm)⟩

/-- This is the actual automorphism factor with an integer factor, not a definition of DPic. -/
theorem intProd_extAut_not_mulEquiv [CharZero k] :
    ¬Nonempty ((Multiplicative ℤ × ExtAut1 k) ≃* (Multiplicative ℤ × ExtAut2 k)) := by
  rintro ⟨e⟩
  exact intProd_g1_not_mulEquiv_intProd_g2
    ⟨((MulEquiv.refl (Multiplicative ℤ)).prodCongr (extAut1 k)).trans
      (e.trans ((MulEquiv.refl (Multiplicative ℤ)).prodCongr (extAut2 k)).symm)⟩

theorem ext_finrank1 : Module.finrank k (ExtZero (data1 k))=3 := by
  simpa using Module.finrank_eq_card_basis ((truncatedBasis k 3).map (extPresentation1 k).toLinearEquiv)

theorem ext_finrank2 : Module.finrank k (ExtZero (data2 k))=4 := by
  simpa using Module.finrank_eq_card_basis ((truncatedBasis k 4).map (extPresentation2 k).toLinearEquiv)

theorem ext_not_algEquiv : ¬Nonempty (ExtZero (data1 k) ≃ₐ[k] ExtZero (data2 k)) := by
  rintro ⟨e⟩
  have h := e.toLinearEquiv.finrank_eq
  rw [ext_finrank1,ext_finrank2] at h
  exact (by decide : (3 : ℕ)≠4) h

end
end MaoLuInvariants

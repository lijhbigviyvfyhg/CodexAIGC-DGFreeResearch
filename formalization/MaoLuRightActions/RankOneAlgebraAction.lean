import MaoLuRightActions.RankOneRingAction
import Mathlib.Algebra.Algebra.Equiv

namespace MaoLuRightActions
noncomputable section
variable {k S M : Type} [CommRing k] [CommRing S] [Algebra k S]
  [AddCommGroup M] [Module S M]

theorem rankOneAction_base_scalar (ρ : S→+*Module.End S M) (e : M≃ₗ[S]S)
    (hρ : ∀ r : k, ρ (algebraMap k S r)=(Module.toModuleEnd S M) (algebraMap k S r)) (r : k) :
    rankOneActionHom ρ e (algebraMap k S r)=algebraMap k S r := by
  have h := rankOneAction_intertwines ρ e (algebraMap k S r) (e.symm 1)
  rw [hρ,e.apply_symm_apply,mul_one] at h
  change e ((algebraMap k S r) • e.symm 1)=rankOneActionHom ρ e (algebraMap k S r) at h
  rw [map_smul,e.apply_symm_apply] at h
  simpa only [smul_eq_mul,mul_one] using h.symm

def rankOneActionAlgHom (ρ : S→+*Module.End S M) (e : M≃ₗ[S]S)
    (hρ : ∀ r : k, ρ (algebraMap k S r)=(Module.toModuleEnd S M) (algebraMap k S r)) : S→ₐ[k]S where
  __ := rankOneActionHom ρ e
  commutes' := rankOneAction_base_scalar ρ e hρ

theorem rankOneActionAlgHom_intertwines (ρ : S→+*Module.End S M) (e : M≃ₗ[S]S)
    (hρ : ∀ r : k, ρ (algebraMap k S r)=(Module.toModuleEnd S M) (algebraMap k S r)) (s : S) (m : M) :
    e (ρ s m)=rankOneActionAlgHom ρ e hρ s*e m := rankOneAction_intertwines ρ e s m

def rankOneActionAlgAut (ρ : S→+*Module.End S M) (e : M≃ₗ[S]S)
    (hscalar : ∀ r : k, ρ (algebraMap k S r)=(Module.toModuleEnd S M) (algebraMap k S r))
    (hρ : Function.Bijective ρ) : S≃ₐ[k]S :=
  AlgEquiv.ofBijective (rankOneActionAlgHom ρ e hscalar) (rankOneAction_bijective ρ e hρ)

end
end MaoLuRightActions

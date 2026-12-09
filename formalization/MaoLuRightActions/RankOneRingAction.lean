import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Equiv.Basic

namespace MaoLuRightActions
noncomputable section
variable (S : Type) [CommRing S]

def scalarEnd : S→+*Module.End S S := Module.toModuleEnd S S

@[simp] theorem scalarEnd_apply (s x : S) : scalarEnd S s x=s*x := rfl

theorem scalarEnd_bijective : Function.Bijective (scalarEnd S) := by
  constructor
  · intro a b h
    have h' := congrArg (fun f : Module.End S S => f 1) h
    simpa only [scalarEnd_apply,mul_one] using h'
  · intro f
    refine ⟨f 1,?_⟩
    apply LinearMap.ext
    intro s
    have h := f.map_smul s (1 : S)
    change f (s*1)=s*f 1 at h
    rw [mul_one] at h
    exact (mul_comm _ _).trans h.symm

def scalarEndEquiv : S≃+*Module.End S S := RingEquiv.ofBijective (scalarEnd S) (scalarEnd_bijective S)

variable {S} {M : Type} [AddCommGroup M] [Module S M]

/-- Transport an actual commuting right action through an actual rank-one
left-module identification and evaluate the resulting scalar endomorphism. -/
def rankOneActionHom (ρ : S→+*Module.End S M) (e : M≃ₗ[S]S) : S→+*S :=
  (scalarEndEquiv S).symm.toRingHom.comp (e.conjRingEquiv.toRingHom.comp ρ)

theorem rankOneAction_intertwines (ρ : S→+*Module.End S M) (e : M≃ₗ[S]S) (s : S) (m : M) :
    e (ρ s m)=rankOneActionHom ρ e s*e m := by
  have h : scalarEnd S (rankOneActionHom ρ e s)=e.conjRingEquiv (ρ s) :=
    (scalarEndEquiv S).apply_symm_apply (e.conjRingEquiv (ρ s))
  have hx := congrArg (fun f : Module.End S S => f (e m)) h
  change rankOneActionHom ρ e s*e m=e (ρ s (e.symm (e m))) at hx
  rw [e.symm_apply_apply] at hx
  exact hx.symm

theorem rankOneAction_bijective (ρ : S→+*Module.End S M) (e : M≃ₗ[S]S)
    (hρ : Function.Bijective ρ) : Function.Bijective (rankOneActionHom ρ e) :=
  (scalarEndEquiv S).symm.bijective.comp (e.conjRingEquiv.bijective.comp hρ)

def rankOneActionAut (ρ : S→+*Module.End S M) (e : M≃ₗ[S]S) (hρ : Function.Bijective ρ) : S≃+*S :=
  RingEquiv.ofBijective (rankOneActionHom ρ e) (rankOneAction_bijective ρ e hρ)

end
end MaoLuRightActions

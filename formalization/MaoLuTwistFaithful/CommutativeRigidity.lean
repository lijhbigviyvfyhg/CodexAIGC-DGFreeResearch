import MaoLuTwistFaithful.ElementActions

namespace MaoLuTwistFaithful
open CategoryTheory
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem commutative_twist_rigidity (f g : S → S)
    (e : ModuleCat.of R S ≅ ModuleCat.of R S)
    (hl : ∀ s x : S, e.hom (s*x)=s*e.hom x)
    (hr : ∀ s x : S, e.hom (x*f s)=e.hom x*g s) : f=g := by
  let c : S := e.hom 1
  let v : S := e.inv 1
  have hv : v*c=1 := by
    rw [←hl v 1,mul_one]
    change (e.inv ≫ e.hom) 1 = 1
    rw [e.inv_hom_id]
    rfl
  funext s
  have he : f s*c=c*g s := by
    rw [←hl (f s) 1]
    simpa only [mul_one,one_mul] using hr s 1
  calc
    f s = (v*c)*f s := by rw [hv,one_mul]
    _ = v*(f s*c) := by ring
    _ = v*(c*g s) := by rw [he]
    _ = g s := by rw [←mul_assoc,hv,one_mul]

end
end MaoLuTwistFaithful

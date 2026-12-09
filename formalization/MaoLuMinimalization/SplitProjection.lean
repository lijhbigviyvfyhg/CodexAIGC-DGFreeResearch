import MaoLuMinimalization.ImageComplex

namespace MaoLuMinimalization
open CategoryTheory Module
noncomputable section
variable {S M N : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

def removeFunctional (g : M→ₗ[S]S) (v : M) : M→ₗ[S]M := LinearMap.id-g.smulRight v

@[simp] theorem removeFunctional_apply (g : M→ₗ[S]S) (v x : M) :
    removeFunctional g v x=x-g x • v := rfl

theorem removeFunctional_range (g : M→ₗ[S]S) (v : M) (hv : g v=1) :
    LinearMap.range (removeFunctional g v)=LinearMap.ker g := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change g (y-g y • v)=0
    simp only [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
  · intro hx
    refine ⟨x,?_⟩
    change x-g x • v=x
    rw [LinearMap.mem_ker.mp hx,zero_smul,sub_zero]

theorem removeFunctional_idempotent (g : M→ₗ[S]S) (v : M) (hv : g v=1) :
    (removeFunctional g v).comp (removeFunctional g v)=removeFunctional g v := by
  apply LinearMap.ext
  intro x
  change (x-g x • v)-g (x-g x • v) • v=x-g x • v
  simp only [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self,zero_smul,sub_zero]

theorem splitBackward_partialInverse (d : M→ₗ[S]N) (g : N→ₗ[S]S) (v : M)
    (hv : g (d v)=1) :
    (g.smulRight v).comp (d.comp (g.smulRight v))=g.smulRight v := by
  apply LinearMap.ext
  intro x
  change g (d (g x • v)) • v=g x • v
  rw [d.map_smul,g.map_smul,hv,smul_eq_mul,mul_one]

end
end MaoLuMinimalization

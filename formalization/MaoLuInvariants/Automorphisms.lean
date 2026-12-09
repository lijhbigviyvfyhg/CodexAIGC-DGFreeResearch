import MaoLuInvariants.Substitution

namespace MaoLuInvariants
open MaoLuExt MaoLu41
noncomputable section
variable {k : Type} [Field k]

theorem aut_ext {n : ℕ} {σ τ : Truncated k n ≃ₐ[k] Truncated k n}
    (h : σ.toAlgHom=τ.toAlgHom) : σ=τ :=
  AlgEquiv.ext (fun x => DFunLike.congr_fun h x)

@[simp] theorem parameterAut1_root (g : G1 k) :
    parameterAut1 g (root k 3)=parameter3 (g.a : k) (b1 g) := subst3_root _ _

@[simp] theorem parameterAut2_root (g : G2 k) :
    parameterAut2 g (root k 4)=parameter4 (g.a : k) (b2 g) (c2 g) := subst4_root _ _ _

theorem aut_linear3_ne_zero (σ : Truncated k 3 ≃ₐ[k] Truncated k 3) :
    coord 1 (σ (root k 3))≠0 := by
  intro hz
  have h := (hom_coords3 σ.toAlgHom (σ.symm (root k 3))).2.1
  change coord 1 (σ (σ.symm (root k 3)))=coord 1 (σ.symm (root k 3))*coord 1 (σ (root k 3)) at h
  rw [σ.apply_symm_apply,hz,mul_zero] at h
  simpa using h

theorem aut_linear4_ne_zero (σ : Truncated k 4 ≃ₐ[k] Truncated k 4) :
    coord 1 (σ (root k 4))≠0 := by
  intro hz
  have h := (hom_coords4 σ.toAlgHom (σ.symm (root k 4))).2.1
  change coord 1 (σ (σ.symm (root k 4)))=coord 1 (σ.symm (root k 4))*coord 1 (σ (root k 4)) at h
  rw [σ.apply_symm_apply,hz,mul_zero] at h
  simpa using h

theorem parameterAut1_injective : Function.Injective (parameterAut1 (k:=k)) := by
  intro g h he
  have hr := congrArg (fun σ : Truncated k 3 ≃ₐ[k] Truncated k 3 => σ (root k 3)) he
  have ha : g.a=h.a := Units.ext (by simpa using congrArg (coord (1 : Fin 3)) hr)
  have hb : b1 g=b1 h := by simpa using congrArg (coord (2 : Fin 3)) hr
  rw [← mk1_parameters g,← mk1_parameters h,ha,hb]

theorem parameterAut2_injective : Function.Injective (parameterAut2 (k:=k)) := by
  intro g h he
  have hr := congrArg (fun σ : Truncated k 4 ≃ₐ[k] Truncated k 4 => σ (root k 4)) he
  have ha : g.a=h.a := Units.ext (by simpa using congrArg (coord (1 : Fin 4)) hr)
  have hb : b2 g=b2 h := by simpa using congrArg (coord (2 : Fin 4)) hr
  have hc : c2 g=c2 h := by simpa using congrArg (coord (3 : Fin 4)) hr
  rw [← mk2_parameters g,← mk2_parameters h,ha,hb,hc]

theorem parameterAut1_surjective : Function.Surjective (parameterAut1 (k:=k)) := by
  intro σ
  let a := Units.mk0 (coord 1 (σ (root k 3))) (aut_linear3_ne_zero σ)
  refine ⟨mk1 a (coord 2 (σ (root k 3))),?_⟩
  apply aut_ext
  apply hom_ext
  change parameterAut1 _ (root k 3)=σ (root k 3)
  rw [parameterAut1_root]
  simpa only [mk1_a,b1_mk1,Units.val_mk0] using
    (zero_constant3 (σ (root k 3)) (hom_root_constant3 σ.toAlgHom)).symm

theorem parameterAut2_surjective : Function.Surjective (parameterAut2 (k:=k)) := by
  intro σ
  let a := Units.mk0 (coord 1 (σ (root k 4))) (aut_linear4_ne_zero σ)
  refine ⟨mk2 a (coord 2 (σ (root k 4))) (coord 3 (σ (root k 4))),?_⟩
  apply aut_ext
  apply hom_ext
  change parameterAut2 _ (root k 4)=σ (root k 4)
  rw [parameterAut2_root]
  simpa only [mk2_a,b2_mk2,c2_mk2,Units.val_mk0] using
    (zero_constant4 (σ (root k 4)) (hom_root_constant4 σ.toAlgHom)).symm

theorem parameterAut1_anti (g h : G1 k) :
    parameterAut1 (g*h)=parameterAut1 h*parameterAut1 g := by
  apply aut_ext
  exact groupSubst1_mul g h

theorem parameterAut2_anti (g h : G2 k) :
    parameterAut2 (g*h)=parameterAut2 h*parameterAut2 g := by
  apply aut_ext
  exact groupSubst2_mul g h

/-- Inversion corrects the anti-homomorphism from row matrices to substitution. -/
def actualAutMap1 : G1 k →* (Truncated k 3 ≃ₐ[k] Truncated k 3) where
  toFun g := parameterAut1 g⁻¹
  map_one' := by
    apply aut_ext
    change groupSubst1 ((1 : G1 k)⁻¹)=AlgHom.id k _
    rw [inv_one,groupSubst1_one]
  map_mul' g h := by rw [mul_inv_rev,parameterAut1_anti]

def actualAutMap2 : G2 k →* (Truncated k 4 ≃ₐ[k] Truncated k 4) where
  toFun g := parameterAut2 g⁻¹
  map_one' := by
    apply aut_ext
    change groupSubst2 ((1 : G2 k)⁻¹)=AlgHom.id k _
    rw [inv_one,groupSubst2_one]
  map_mul' g h := by rw [mul_inv_rev,parameterAut2_anti]

def truncatedAut1 (k : Type) [Field k] :
    G1 k ≃* (Truncated k 3 ≃ₐ[k] Truncated k 3) :=
  MulEquiv.ofBijective actualAutMap1 (by
    constructor
    · intro g h he; exact inv_injective (parameterAut1_injective he)
    · intro σ; obtain ⟨g,hg⟩ := parameterAut1_surjective σ
      exact ⟨g⁻¹,by simpa only [actualAutMap1,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv] using hg⟩)

def truncatedAut2 (k : Type) [Field k] :
    G2 k ≃* (Truncated k 4 ≃ₐ[k] Truncated k 4) :=
  MulEquiv.ofBijective actualAutMap2 (by
    constructor
    · intro g h he; exact inv_injective (parameterAut2_injective he)
    · intro σ; obtain ⟨g,hg⟩ := parameterAut2_surjective σ
      exact ⟨g⁻¹,by simpa only [actualAutMap2,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv] using hg⟩)

end
end MaoLuInvariants

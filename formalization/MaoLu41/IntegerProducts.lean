import MaoLu41.NormalInvariant

namespace MaoLu41
variable {k : Type*} [Field k] [CharZero k]

theorem central_conjugate {G : Type*} [Group G] {z : G} (hz : z ∈ Subgroup.center G)
    (g : G) : g*z*g⁻¹ = z := by
  rw [Subgroup.mem_center_iff.mp hz g,mul_assoc,mul_inv_cancel,mul_one]

theorem conjugate_by_central {G : Type*} [Group G] {z : G} (hz : z ∈ Subgroup.center G)
    (g : G) : z*g*z⁻¹ = g := by
  rw [← Subgroup.mem_center_iff.mp hz g,mul_assoc,mul_inv_cancel,mul_one]

theorem g1_central_eq_one {g : G1 k} (hg : g ∈ Subgroup.center (G1 k)) : g = 1 := by
  have h1 := conjugate_by_central hg (u1 1)
  rw [conjugate_u1] at h1
  have hi : g.a⁻¹ = 1 := Units.ext (by simpa using u1_injective h1)
  have ha : g.a = 1 := inv_eq_one.mp hi
  have hp : g = u1 (g.x 0) := kernel1_param ha
  have h2 := central_conjugate hg (Weighted.diag half)
  rw [hp,conjugate_u1] at h2
  have hs : (2:k)*g.x 0 = g.x 0 := by simpa [half] using u1_injective h2
  have hz : g.x 0 = 0 := by
    calc
      _ = (2:k)*g.x 0 - g.x 0 := by ring
      _ = 0 := sub_eq_zero.mpr hs
  rw [hp,hz,u1_zero]

theorem g2_central_eq_one {g : G2 k} (hg : g ∈ Subgroup.center (G2 k)) : g = 1 := by
  have h1 := conjugate_by_central hg (u2 1 0)
  rw [conjugate_u2] at h1
  have hi : g.a⁻¹ = 1 := Units.ext (by simpa using congrArg (fun h => h.x 0) h1)
  have ha : g.a = 1 := inv_eq_one.mp hi
  have hp : g = Weighted.u g.x := Weighted.eq_u_of_mem_kernel ha
  have h2 := central_conjugate hg (Weighted.diag half)
  rw [hp,Weighted.conjugate_u] at h2
  have hx (i : Fin 2) : (2:k)^weight2 i*g.x i = g.x i := by
    simpa [half] using congrArg (fun h => h.x i) h2
  have hs : (2:k)*g.x 0 = g.x 0 := by simpa [weight2] using hx 0
  have ht : (4:k)*g.x 1 = g.x 1 := by norm_num [weight2] at hx; exact hx 1
  have hs0 : g.x 0 = 0 := by
    calc
      _ = (2:k)*g.x 0 - g.x 0 := by ring
      _ = 0 := sub_eq_zero.mpr hs
  have ht3 : (3:k)*g.x 1 = 0 := by
    calc
      _ = (4:k)*g.x 1 - g.x 1 := by ring
      _ = 0 := sub_eq_zero.mpr ht
  have ht0 : g.x 1 = 0 := (mul_eq_zero.mp ht3).resolve_left (by norm_num)
  apply Weighted.ext
  · exact ha
  · funext i; fin_cases i
    · exact hs0
    · exact ht0

theorem g1_center_eq_bot : Subgroup.center (G1 k) = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  exact Subgroup.mem_bot.mpr (g1_central_eq_one hg)

theorem g2_center_eq_bot : Subgroup.center (G2 k) = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  exact Subgroup.mem_bot.mpr (g2_central_eq_one hg)

section AbstractCenters
variable {G H : Type*} [Group G] [Group H]

theorem center_map_equiv (e : G ≃* H) :
    (Subgroup.center G).map e.toMonoidHom = Subgroup.center H := by
  ext y
  rw [Subgroup.mem_map_equiv,Subgroup.mem_center_iff,Subgroup.mem_center_iff]
  constructor
  · intro h x
    apply e.symm.injective
    simpa using h (e.symm x)
  · intro h x
    apply e.injective
    simpa using h (e x)

theorem center_prod_eq_ker_snd (A : Type*) [CommGroup A]
    (hg : Subgroup.center G = ⊥) :
    Subgroup.center (A×G) = (MonoidHom.snd A G).ker := by
  ext z
  constructor
  · intro hz
    change z.2 = 1
    have hc : z.2 ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro x
      exact congrArg Prod.snd (Subgroup.mem_center_iff.mp hz (1,x))
    simpa [hg] using hc
  · intro hz
    change z.2 = 1 at hz
    rw [Subgroup.mem_center_iff]
    rintro ⟨a,g⟩
    apply Prod.ext
    · exact mul_comm _ _
    · simp [hz]

noncomputable def quotientCenterProdEquiv (A : Type*) [CommGroup A]
    (hg : Subgroup.center G = ⊥) :
    ((A×G) ⧸ Subgroup.center (A×G)) ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq (center_prod_eq_ker_snd A hg)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd A G) (fun g => ⟨(1,g),rfl⟩))

/-- Cancellation here is proved by quotienting by the center, with explicit hypotheses. -/
noncomputable def cancel_commutative_factor_of_trivial_centers (A B : Type*)
    [CommGroup A] [CommGroup B] (hg : Subgroup.center G = ⊥) (hh : Subgroup.center H = ⊥)
    (e : (A×G) ≃* (B×H)) : G ≃* H :=
  (quotientCenterProdEquiv A hg).symm.trans
    ((QuotientGroup.congr _ _ e (center_map_equiv e)).trans (quotientCenterProdEquiv B hh))

end AbstractCenters

theorem intProd_g1_not_mulEquiv_intProd_g2 :
    ¬ Nonempty ((Multiplicative ℤ × G1 k) ≃* (Multiplicative ℤ × G2 k)) := by
  rintro ⟨e⟩
  exact g1_not_mulEquiv_g2 ⟨cancel_commutative_factor_of_trivial_centers
    (Multiplicative ℤ) (Multiplicative ℤ) g1_center_eq_bot g2_center_eq_bot e⟩

end MaoLu41

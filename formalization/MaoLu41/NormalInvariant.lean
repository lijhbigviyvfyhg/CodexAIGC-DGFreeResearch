import MaoLu41.DerivedSubgroups

namespace MaoLu41

/-- A purely abstract group property, quantifying over every normal subgroup. -/
def MinimalNormalDerived (G : Type*) [Group G] : Prop :=
  commutator G ≠ ⊥ ∧ ∀ N : Subgroup G,
    N.Normal → N ≤ commutator G → N = ⊥ ∨ N = commutator G

theorem commutator_map_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (commutator G).map e.toMonoidHom = commutator H := by
  rw [map_commutator_eq,MonoidHom.range_eq_top.mpr e.surjective]
  rfl

theorem minimalNormalDerived_transport {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (h : MinimalNormalDerived G) : MinimalNormalDerived H := by
  constructor
  · intro hz
    apply h.1
    apply Subgroup.map_injective (f:=e.toMonoidHom) e.injective
    rw [commutator_map_equiv,Subgroup.map_bot,hz]
  · intro N hn hle
    have hm : (N.map e.symm.toMonoidHom).Normal := hn.map _ e.symm.surjective
    have hl : N.map e.symm.toMonoidHom ≤ commutator G := by
      rw [← commutator_map_equiv e.symm]
      exact Subgroup.map_mono hle
    rcases h.2 _ hm hl with hb | hd
    · left
      apply Subgroup.map_injective (f:=e.symm.toMonoidHom) e.symm.injective
      simpa using hb
    · right
      apply Subgroup.map_injective (f:=e.symm.toMonoidHom) e.symm.injective
      simpa only [commutator_map_equiv] using hd

theorem minimalNormalDerived_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    MinimalNormalDerived G ↔ MinimalNormalDerived H :=
  ⟨minimalNormalDerived_transport e, minimalNormalDerived_transport e.symm⟩

variable {k : Type*} [Field k]

@[simp] theorem u1_eq_one_iff (s : k) : u1 s = 1 ↔ s = 0 := by
  rw [← u1_zero, u1_injective.eq_iff]

@[simp] theorem u2_eq_one_iff (s t : k) : u2 s t = 1 ↔ s = 0 ∧ t = 0 := by
  rw [← u2_zero]
  change (fun p : k×k => u2 p.1 p.2) (s,t) = (fun p : k×k => u2 p.1 p.2) (0,0) ↔ _
  rw [u2_injective.eq_iff,Prod.mk.injEq]

theorem K1_ne_bot : K1 (k:=k) ≠ ⊥ := by
  intro h
  have hm : u1 (1:k) ∈ K1 := by simp
  rw [h,Subgroup.mem_bot,u1_eq_one_iff] at hm
  exact one_ne_zero hm

theorem normal_subgroup_K1 (N : Subgroup (G1 k)) (hn : N.Normal) (hle : N ≤ K1) :
    N = ⊥ ∨ N = K1 := by
  classical
  by_cases hz : N = ⊥
  · exact Or.inl hz
  right
  apply le_antisymm hle
  obtain ⟨g,hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hz
  have hparam := kernel1_param (hle g.property)
  have hs : g.val.x 0 ≠ 0 := by
    intro hs
    apply hg
    apply Subtype.ext
    rw [hparam,hs,u1_zero]
    rfl
  intro z hz
  rw [kernel1_param hz]
  by_cases ht : z.x 0 = 0
  · simp [ht]
  let a : kˣ := Units.mk0 (g.val.x 0 / z.x 0) (div_ne_zero hs ht)
  have ha : (↑a⁻¹:k) * g.val.x 0 = z.x 0 := by
    dsimp [a]
    simp only [Units.val_inv_eq_inv_val,Units.val_mk0]
    field_simp
  have hgN : u1 (g.val.x 0) ∈ N := by rw [← hparam]; exact g.property
  have hc := hn.conj_mem _ hgN (Weighted.diag a)
  simpa only [conjugate_u1,Weighted.diag_a,ha] using hc

/-- A coordinate hyperplane in the linearized unipotent kernel. -/
def coordinateSubgroup (j : Fin 2) : Subgroup (G2 k) where
  carrier := {g | g.a = 1 ∧ g.x j = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg,hx⟩ ⟨hh,hy⟩
    constructor <;> simp [hg,hh,hx,hy]
  inv_mem' := by
    rintro g ⟨hg,hx⟩
    constructor <;> simp [hg,hx]

instance coordinateSubgroup_normal (j : Fin 2) : (coordinateSubgroup (k:=k) j).Normal where
  conj_mem n hn g := by
    rcases hn with ⟨ha,hx⟩
    have hu : n = Weighted.u n.x := Weighted.eq_u_of_mem_kernel ha
    rw [hu,Weighted.conjugate_u]
    constructor
    · rfl
    · simp [hx]

def V : Subgroup (G2 k) := coordinateSubgroup 0
def P : Subgroup (G2 k) := coordinateSubgroup 1

instance : (V (k:=k)).Normal := coordinateSubgroup_normal 0
instance : (P (k:=k)).Normal := coordinateSubgroup_normal 1

@[simp] theorem mem_V (g : G2 k) : g ∈ V ↔ g.a = 1 ∧ g.x 0 = 0 := Iff.rfl
@[simp] theorem mem_P (g : G2 k) : g ∈ P ↔ g.a = 1 ∧ g.x 1 = 0 := Iff.rfl
@[simp] theorem u2_mem_V (s t : k) : u2 s t ∈ V ↔ s = 0 := by simp
@[simp] theorem u2_mem_P (s t : k) : u2 s t ∈ P ↔ t = s^2 := by simp [sub_eq_zero]

theorem V_le_K2 : V (k:=k) ≤ K2 := fun _ hg => hg.1
theorem P_le_K2 : P (k:=k) ≤ K2 := fun _ hg => hg.1

theorem V_ne_bot : V (k:=k) ≠ ⊥ := by
  intro h
  have hm : u2 (0:k) 1 ∈ V := by simp
  rw [h,Subgroup.mem_bot,u2_eq_one_iff] at hm
  exact one_ne_zero hm.2

theorem P_ne_bot : P (k:=k) ≠ ⊥ := by
  intro h
  have hm : u2 (1:k) 1 ∈ P := by simp
  rw [h,Subgroup.mem_bot,u2_eq_one_iff] at hm
  exact one_ne_zero hm.1

theorem V_ne_K2 : V (k:=k) ≠ K2 := by
  intro h
  have hm : u2 (1:k) 0 ∈ V := by rw [h]; simp
  simpa using hm

theorem P_ne_K2 : P (k:=k) ≠ K2 := by
  intro h
  have hm : u2 (0:k) 1 ∈ P := by rw [h]; simp
  simpa using hm

theorem V_ne_P : V (k:=k) ≠ P := by
  intro h
  have hm : u2 (0:k) 1 ∈ P := by rw [← h]; simp
  simpa using hm

theorem K2_ne_bot : K2 (k:=k) ≠ ⊥ := by
  intro h
  apply V_ne_bot (k:=k)
  exact le_antisymm (h ▸ V_le_K2) bot_le

variable [CharZero k]

theorem g1_minimal_normal_derived : MinimalNormalDerived (G1 k) := by
  rw [MinimalNormalDerived,g1_commutator_eq_kernel]
  exact ⟨K1_ne_bot,normal_subgroup_K1⟩

theorem g2_not_minimal_normal_derived : ¬ MinimalNormalDerived (G2 k) := by
  intro h
  have hle : V (k:=k) ≤ commutator (G2 k) := by
    rw [g2_commutator_eq_kernel]; exact V_le_K2
  have hv := h.2 V inferInstance hle
  rcases hv with hb | hk
  · exact V_ne_bot hb
  · exact V_ne_K2 (hk.trans g2_commutator_eq_kernel)

theorem g1_not_mulEquiv_g2 : ¬ Nonempty (G1 k ≃* G2 k) := by
  rintro ⟨e⟩
  exact g2_not_minimal_normal_derived (minimalNormalDerived_transport e g1_minimal_normal_derived)

end MaoLu41

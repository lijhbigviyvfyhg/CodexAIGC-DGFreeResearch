import MaoLuResolution.Basic

namespace MaoLuResolution
open MaoLuDG
noncomputable section
variable {R : Type} [CommRing R]

theorem d1_even {m : ℕ} {x : A R} (hx : InDegree (2*m) x) (y : A R) :
    d1 R (x*y)=d1 R x*y+x*d1 R y := mul_even (data1 R) hx y
theorem d1_odd {m : ℕ} {x : A R} (hx : InDegree (2*m+1) x) (y : A R) :
    d1 R (x*y)=d1 R x*y-x*d1 R y := mul_odd (data1 R) hx y
theorem d2_even {m : ℕ} {x : A R} (hx : InDegree (2*m) x) (y : A R) :
    d2 R (x*y)=d2 R x*y+x*d2 R y := mul_even (data2 R) hx y
theorem d2_odd {m : ℕ} {x : A R} (hx : InDegree (2*m+1) x) (y : A R) :
    d2 R (x*y)=d2 R x*y-x*d2 R y := mul_odd (data2 R) hx y

theorem normalize_odd_right {D : DGData R} (G : CycleGenerators D)
    (hc : InDegree 2 G.c) (hn : ∀ m, NormalizeOdd D.d G.c m) (m : ℕ)
    (x : A R) (hx : InDegree (2*m+1) x) (hd : D.d x=0) :
    ∃ r : R, ∃ v : A R, InDegree (2*m) v ∧ x=r • (G.c^m*gen R 2)+D.d v := by
  obtain ⟨r,w,_,hw⟩:=hn m x hx hd
  have hright : D.d (G.c^m*gen R 2)=0 := by
    rw [D.leibniz,G.pow_closed,G.z_closed,zero_mul,mul_zero,add_zero]
  have heq : closedClass D x hd=closedClass D (r • (G.c^m*gen R 2)) (by simp [hright]) := by
    rw [closedClass_normal D x _ hd (G.odd_closed m) r w hw,closedClass_smul]
    congr 1
    rw [← zClass_mul_cClass_pow,closedClass_mul,← cClass_pow]
    exact (zClass_commute_cClass G).pow_right m |>.eq
  obtain ⟨v,hv⟩:=(closedClass_eq_iff D _ _ _ _).mp heq
  have ht : InDegree (2*m+1) (x-r • (G.c^m*gen R 2)) :=
    inDegree_sub hx (inDegree_smul r (by simpa using inDegree_mul (inDegree_pow hc m) (inDegree_gen (R:=R) 2)))
  refine ⟨r,degreeProj (2*m) v,degreeProj_degree _ _,?_⟩
  rw [differential_degreeProj,hv,degreeProj_self ht]
  abel

theorem normalize1_odd_right (m : ℕ) (x : A R) (hx : InDegree (2*m+1) x) (hd : d1 R x=0) :
    ∃ r : R, ∃ v : A R, InDegree (2*m) v ∧ x=r • (cycle1 R^m*gen R 2)+d1 R v :=
  normalize_odd_right (generators1 R) cycle1_degree (fun k => (normalize1_even_odd k).2) m x hx hd

theorem normalize2_odd_right (m : ℕ) (x : A R) (hx : InDegree (2*m+1) x) (hd : d2 R x=0) :
    ∃ r : R, ∃ v : A R, InDegree (2*m) v ∧ x=r • (cycle2 R^m*gen R 2)+d2 R v :=
  normalize_odd_right (generators2 R) cycle2_degree (fun k => (normalize2_even_odd k).2) m x hx hd

theorem even_scalar_boundary {D : DGData R} (G : CycleGenerators D)
    (hodd : ∀ (v : A R) (r : R) (m : ℕ), D.d v=r • (gen R 2*G.c^m) → r=0)
    {v : A R} {r : R} {m : ℕ} (h : D.d v=r • G.c^m) : r=0 := by
  apply hodd (-(gen R 2*v)) r m
  rw [map_neg,D.leibniz,G.z_closed,zero_mul,zero_add,signMap_gen,neg_mul,neg_neg,h,mul_smul_comm]

theorem even_scalar_boundary1 {v : A R} {r : R} {m : ℕ} (h : d1 R v=r • cycle1 R^m) : r=0 :=
  even_scalar_boundary (generators1 R) (fun _ _ _ h => cycle1_odd_scalar_boundary h) h

theorem even_scalar_boundary2 {v : A R} {r : R} {m : ℕ} (h : d2 R v=r • cycle2 R^m) : r=0 :=
  even_scalar_boundary (generators2 R) (fun _ _ _ h => cycle2_odd_scalar_boundary h) h

theorem right_odd_scalar_boundary1 {v : A R} {r : R} {m : ℕ}
    (h : d1 R v=r • (cycle1 R^m*gen R 2)) : r=0 := by
  have hc : r • (cClass (generators1 R)^m*zClass (generators1 R))=0 := by
    rw [cClass_pow,zClass,← closedClass_mul,← closedClass_smul]
    exact (closedClass_eq_zero_iff (data1 R) _ _).mpr ⟨v,h⟩
  have hi := modelToCohomology_injective1 (R:=R)
  have hr : modelToCohomology (generators1 R) (TrivSqZeroExt.inr (Polynomial.monomial m r))=
      modelToCohomology (generators1 R) 0 := by
    rw [modelToCohomology_odd,map_zero,(zClass_commute_cClass (generators1 R)).pow_right m |>.eq]
    exact hc
  have hq := congrArg (fun p : CohomologyModel R => p.snd.coeff m) (hi hr)
  simpa using hq

theorem right_odd_scalar_boundary2 {v : A R} {r : R} {m : ℕ}
    (h : d2 R v=r • (cycle2 R^m*gen R 2)) : r=0 := by
  have hc : r • (cClass (generators2 R)^m*zClass (generators2 R))=0 := by
    rw [cClass_pow,zClass,← closedClass_mul,← closedClass_smul]
    exact (closedClass_eq_zero_iff (data2 R) _ _).mpr ⟨v,h⟩
  have hi := modelToCohomology_injective2 (R:=R)
  have hr : modelToCohomology (generators2 R) (TrivSqZeroExt.inr (Polynomial.monomial m r))=
      modelToCohomology (generators2 R) 0 := by
    rw [modelToCohomology_odd,map_zero,(zClass_commute_cClass (generators2 R)).pow_right m |>.eq]
    exact hc
  have hq := congrArg (fun p : CohomologyModel R => p.snd.coeff m) (hi hr)
  simpa using hq

end
end MaoLuResolution

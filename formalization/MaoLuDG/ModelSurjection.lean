import MaoLuDG.ModelInjection

namespace MaoLuDG
open Polynomial TrivSqZeroExt
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R}

theorem CycleGenerators.pow_closed (G : CycleGenerators D) (m : ℕ) : D.d (G.c^m)=0 := by
  induction m with
  | zero => simpa using D.scalar_zero 1
  | succ m ih => simp [pow_succ,D.leibniz,ih,G.c_closed]

theorem CycleGenerators.odd_closed (G : CycleGenerators D) (m : ℕ) : D.d (gen R 2*G.c^m)=0 := by
  simp [D.leibniz,G.z_closed,G.pow_closed]

theorem cClass_pow (G : CycleGenerators D) (m : ℕ) :
    cClass G^m=closedClass D (G.c^m) (G.pow_closed m) :=
  (map_pow (cohomologyMk D) (⟨G.c,G.c_closed⟩ : cyclesAlgebra D) m).symm

theorem zClass_mul_cClass_pow (G : CycleGenerators D) (m : ℕ) :
    zClass G*cClass G^m=closedClass D (gen R 2*G.c^m) (G.odd_closed m) := by
  rw [cClass_pow,zClass,← closedClass_mul]

theorem modelToCohomology_surjective (G : CycleGenerators D)
    (heven : ∀ m, NormalizeEven D.d G.c m) (hodd : ∀ m, NormalizeOdd D.d G.c m) :
    Function.Surjective (modelToCohomology G) := by
  have hclass : ∀ x, ∀ hx : D.d x=0, closedClass D x hx ∈ (modelToCohomology G).range := by
    intro x hx
    have h : ∃ hx : D.d x=0, closedClass D x hx ∈ (modelToCohomology G).range := by
      refine homogeneous_cycle_induction D (P:=fun x => ∃ hx : D.d x=0,
        closedClass D x hx ∈ (modelToCohomology G).range) ?_ ?_ ?_ hx
      · refine ⟨map_zero _,0,?_⟩
        change modelToCohomology G 0=cohomologyMk D 0
        simp
      · intro n x hxn hdx
        refine ⟨hdx,?_⟩
        by_cases hpar : n%2=0
        · have hn : n=2*(n/2) := by omega
          have hxn' : InDegree (2*(n/2)) x := hn ▸ hxn
          obtain ⟨r,v,_,hform⟩:=heven (n/2) x hxn' hdx
          refine ⟨inl (monomial (n/2) r),?_⟩
          change modelToCohomology G (inl (monomial (n/2) r))=closedClass D x hdx
          rw [modelToCohomology_even,cClass_pow]
          exact (closedClass_normal D x (G.c^(n/2)) hdx (G.pow_closed _) r v hform).symm
        · have hn : n=2*(n/2)+1 := by omega
          have hxn' : InDegree (2*(n/2)+1) x := hn ▸ hxn
          obtain ⟨r,v,_,hform⟩:=hodd (n/2) x hxn' hdx
          refine ⟨inr (monomial (n/2) r),?_⟩
          change modelToCohomology G (inr (monomial (n/2) r))=closedClass D x hdx
          rw [modelToCohomology_odd,zClass_mul_cClass_pow]
          exact (closedClass_normal D x (gen R 2*G.c^(n/2)) hdx (G.odd_closed _) r v hform).symm
      · intro x y hx hy
        rcases hx with ⟨hx,hfx⟩
        rcases hy with ⟨hy,hfy⟩
        refine ⟨by simp [map_add,hx,hy],?_⟩
        rw [closedClass_add]
        exact (modelToCohomology G).range.add_mem hfx hfy
    exact h.choose_spec
  intro q
  obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
  exact hclass x.val x.property

theorem modelToCohomology_surjective1 : Function.Surjective (modelToCohomology (generators1 R)) :=
  modelToCohomology_surjective _ (fun m => (normalize1_even_odd m).1) (fun m => (normalize1_even_odd m).2)

theorem modelToCohomology_surjective2 : Function.Surjective (modelToCohomology (generators2 R)) :=
  modelToCohomology_surjective _ (fun m => (normalize2_even_odd m).1) (fun m => (normalize2_even_odd m).2)

def cohomologyModelEquiv1 (R : Type) [CommRing R] : CohomologyModel R ≃ₐ[R] CohomologyRing (data1 R) :=
  AlgEquiv.ofBijective (modelToCohomology (generators1 R)) ⟨modelToCohomology_injective1,modelToCohomology_surjective1⟩

def cohomologyModelEquiv2 (R : Type) [CommRing R] : CohomologyModel R ≃ₐ[R] CohomologyRing (data2 R) :=
  AlgEquiv.ofBijective (modelToCohomology (generators2 R)) ⟨modelToCohomology_injective2,modelToCohomology_surjective2⟩

end
end MaoLuDG

import MaoLuDG.HomogeneousCycles

namespace MaoLuDG
noncomputable section
open scoped DirectSum
variable {R : Type} [CommRing R]

theorem degreeProj_zero_d (D : DGData R) (x : PaperAlgebra R) : degreeProj 0 (D.d x)=0 := by
  have h : (degreeProj (R:=R) 0).comp D.d=0 := by
    apply linear_word_ext
    intro w
    exact degreeProj_other (D.degree (inDegree_word w)) (by omega)
  exact DFunLike.congr_fun h x

theorem degreeProj_boundary (D : DGData R) (n : ℕ) {x : PaperAlgebra R}
    (hx : x ∈ LinearMap.range D.d) : degreeProj n x ∈ LinearMap.range D.d := by
  rcases hx with ⟨v,rfl⟩
  cases n with
  | zero => rw [degreeProj_zero_d];exact ⟨0,map_zero _⟩
  | succ n => exact ⟨degreeProj n v,differential_degreeProj D n v⟩

def cycleProjection (D : DGData R) (n : ℕ) : cyclesAlgebra D →ₗ[R] cyclesAlgebra D where
  toFun x := ⟨degreeProj n x.val,degreeProj_closed D n x.property⟩
  map_add' x y := Subtype.ext (map_add (degreeProj n) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (degreeProj n) r x.val)

/-- A linear map descends to the genuine ideal quotient, without requiring multiplicativity. -/
def idealQuotientLinearLift {A M : Type} [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
    (I : Ideal A) [I.IsTwoSided] (f : A →ₗ[R] M) (hf : ∀ x ∈ I, f x=0) : A ⧸ I →ₗ[R] M :=
  ((I.restrictScalars R).liftQ f (by intro x hx;exact hf x hx)).comp
    (Submodule.Quotient.restrictScalarsEquiv R I).symm.toLinearMap

@[simp] theorem idealQuotientLinearLift_mk {A M : Type} [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
    (I : Ideal A) [I.IsTwoSided] (f : A →ₗ[R] M) (hf : ∀ x ∈ I, f x=0) (x : A) :
    idealQuotientLinearLift I f hf (Ideal.Quotient.mk I x)=f x := rfl

def cohomologyProj (D : DGData R) (n : ℕ) : CohomologyRing D →ₗ[R] CohomologyRing D :=
  idealQuotientLinearLift (boundaryIdeal D) ((cohomologyMk D).toLinearMap.comp (cycleProjection D n)) (by
    intro x hx
    change closedClass D (degreeProj n x.val) (degreeProj_closed D n x.property)=0
    exact (closedClass_eq_zero_iff D _ _).mpr (degreeProj_boundary D n hx))

@[simp] theorem cohomologyProj_class (D : DGData R) (n : ℕ) (x : PaperAlgebra R) (hx : D.d x=0) :
    cohomologyProj D n (closedClass D x hx)=closedClass D (degreeProj n x) (degreeProj_closed D n hx) := rfl

def cyclesDegree (D : DGData R) (n : ℕ) : Submodule R (cyclesAlgebra D) :=
  (degreePiece R (Fin 3) n).comap (cyclesAlgebra D).val.toLinearMap

def cohomologyDegree (D : DGData R) (n : ℕ) : Submodule R (CohomologyRing D) :=
  (cyclesDegree D n).map (cohomologyMk D).toLinearMap

theorem closedClass_mem_degree (D : DGData R) {n : ℕ} {x : PaperAlgebra R}
    (hx : D.d x=0) (hdeg : InDegree n x) : closedClass D x hx ∈ cohomologyDegree D n :=
  ⟨⟨x,hx⟩,hdeg,rfl⟩

theorem cohomologyProj_self (D : DGData R) {n : ℕ} {x : CohomologyRing D}
    (hx : x ∈ cohomologyDegree D n) : cohomologyProj D n x=x := by
  rcases hx with ⟨y,hy,rfl⟩
  change InDegree n y.val at hy
  change cohomologyProj D n (closedClass D y.val y.property)=closedClass D y.val y.property
  rw [cohomologyProj_class]
  exact congrArg (cohomologyMk D) (Subtype.ext (degreeProj_self hy))

theorem cohomologyProj_other (D : DGData R) {n m : ℕ} {x : CohomologyRing D}
    (hx : x ∈ cohomologyDegree D m) (hmn : m≠n) : cohomologyProj D n x=0 := by
  rcases hx with ⟨y,hy,rfl⟩
  change InDegree m y.val at hy
  change cohomologyProj D n (closedClass D y.val y.property)=0
  rw [cohomologyProj_class]
  exact (congrArg (cohomologyMk D) (show (⟨degreeProj n y.val,degreeProj_closed D n y.property⟩ : cyclesAlgebra D)=0
    from Subtype.ext (degreeProj_other hy hmn))).trans (map_zero (cohomologyMk D))

theorem cohomologyDegree_iSup (D : DGData R) : (⨆ n, cohomologyDegree D n)=⊤ := by
  apply top_unique
  intro q _
  obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
  have h : ∃ hx : D.d x.val=0, closedClass D x.val hx ∈ ⨆ n, cohomologyDegree D n := by
    refine homogeneous_cycle_induction D (P:=fun x => ∃ hx : D.d x=0,
      closedClass D x hx ∈ ⨆ n, cohomologyDegree D n) ?_ ?_ ?_ x.property
    · refine ⟨map_zero _,?_⟩
      change cohomologyMk D 0 ∈ ⨆ n, cohomologyDegree D n
      simpa using (⨆ n, cohomologyDegree D n).zero_mem
    · intro n y hy hdy
      exact ⟨hdy,le_iSup (cohomologyDegree D) n (closedClass_mem_degree D hdy hy)⟩
    · intro y z hy hz
      rcases hy with ⟨hy,hfy⟩
      rcases hz with ⟨hz,hfz⟩
      refine ⟨by simp [map_add,hy,hz],?_⟩
      rw [closedClass_add]
      exact (⨆ n, cohomologyDegree D n).add_mem hfy hfz
  exact h.choose_spec

theorem cohomologyDegree_independent (D : DGData R) : iSupIndep (cohomologyDegree D) := by
  rw [iSupIndep_def]
  intro n
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  have hl : (⨆ m≠n, cohomologyDegree D m) ≤ LinearMap.ker (cohomologyProj D n) := by
    apply iSup_le
    intro m
    apply iSup_le
    intro hmn y hy
    exact cohomologyProj_other D hy hmn
  have hz : cohomologyProj D n x=0 := hl hy
  rwa [cohomologyProj_self D hx] at hz

theorem cohomologyDegree_isInternal (D : DGData R) : DirectSum.IsInternal (cohomologyDegree D) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (cohomologyDegree_independent D) (cohomologyDegree_iSup D)

instance cohomologyDegree_gradedMonoid (D : DGData R) : SetLike.GradedMonoid (cohomologyDegree D) where
  one_mem := by
    refine ⟨1,?_,?_⟩
    · change InDegree 0 (1 : PaperAlgebra R)
      simpa using inDegree_scalar (R:=R) (L:=Fin 3) 1
    · exact map_one (cohomologyMk D)
  mul_mem n m x y hx hy := by
    rcases hx with ⟨u,hu,rfl⟩
    rcases hy with ⟨v,hv,rfl⟩
    exact ⟨u*v,inDegree_mul hu hv,map_mul (cohomologyMk D) u v⟩

instance cohomologyDegree_gradedAlgebra (D : DGData R) : GradedAlgebra (cohomologyDegree D) :=
  (cohomologyDegree_isInternal D).gradedAlgebra

def cohomologyDirectSumEquiv (D : DGData R) :
    (⨁ n : ℕ, cohomologyDegree D n) ≃ₐ[R] CohomologyRing D := (cohomologyDegree_isInternal D).coeAlgEquiv

end
end MaoLuDG

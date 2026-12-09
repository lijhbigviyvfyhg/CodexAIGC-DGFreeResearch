import MaoLuDG.ModelSurjection

namespace MaoLuDG
open Polynomial TrivSqZeroExt
noncomputable section

variable (B : Type) [CommRing B]

def squareIdeal : Ideal B[X] := Ideal.span {X^2}
abbrev SquareQuotient := B[X] ⧸ squareIdeal B

def quotientToDual : SquareQuotient B →ₐ[B] DualNumber B :=
  Ideal.Quotient.liftₐ (squareIdeal B) (aeval (DualNumber.eps : DualNumber B)) (by
    have hk : squareIdeal B ≤ RingHom.ker (aeval (DualNumber.eps : DualNumber B)).toRingHom := by
      apply Ideal.span_le.mpr
      intro p hp
      obtain rfl:=Set.mem_singleton_iff.mp hp
      change aeval (DualNumber.eps : DualNumber B) (X^2)=0
      simp [pow_two,DualNumber.eps_mul_eps]
    intro p hp
    exact hk hp)

@[simp] theorem quotientToDual_mk (p : B[X]) :
    quotientToDual B (Ideal.Quotient.mk (squareIdeal B) p)=aeval (DualNumber.eps : DualNumber B) p := rfl

def quotientEps : SquareQuotient B := Ideal.Quotient.mk (squareIdeal B) X

theorem quotientEps_square : quotientEps B*quotientEps B=0 := by
  change Ideal.Quotient.mk (squareIdeal B) X*Ideal.Quotient.mk (squareIdeal B) X=0
  rw [← map_mul,← pow_two]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))

def dualToQuotient : DualNumber B →ₐ[B] SquareQuotient B :=
  DualNumber.lift ⟨(Algebra.ofId B (SquareQuotient B),quotientEps B),quotientEps_square B,
    fun b => Algebra.commute_algebraMap_right b (quotientEps B)⟩

@[simp] theorem dualToQuotient_eps : dualToQuotient B (DualNumber.eps : DualNumber B)=quotientEps B :=
  DualNumber.lift_apply_eps _

@[simp] theorem dualToQuotient_inl (b : B) : dualToQuotient B (inl b)=algebraMap B (SquareQuotient B) b :=
  DualNumber.lift_apply_inl _ _

theorem quotientDual_left_inv (q : SquareQuotient B) : dualToQuotient B (quotientToDual B q)=q := by
  have h : ((dualToQuotient B).comp (quotientToDual B)).comp (Ideal.Quotient.mkₐ B (squareIdeal B))=
      Ideal.Quotient.mkₐ B (squareIdeal B) := by
    apply Polynomial.algHom_ext
    change dualToQuotient B (quotientToDual B (Ideal.Quotient.mk (squareIdeal B) X))=quotientEps B
    rw [quotientToDual_mk,aeval_X,dualToQuotient_eps]
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective q
  exact DFunLike.congr_fun h p

theorem quotientDual_right_inv (q : DualNumber B) : quotientToDual B (dualToQuotient B q)=q := by
  have h : (quotientToDual B).comp (dualToQuotient B)=AlgHom.id B (DualNumber B) := by
    apply DualNumber.algHom_ext
    change quotientToDual B (dualToQuotient B (DualNumber.eps : DualNumber B))=DualNumber.eps
    rw [dualToQuotient_eps,quotientEps,quotientToDual_mk,aeval_X]
  exact DFunLike.congr_fun h q

def quotientDualEquiv : SquareQuotient B ≃ₐ[B] DualNumber B :=
  AlgEquiv.ofBijective (quotientToDual B)
    ⟨Function.LeftInverse.injective (show Function.LeftInverse (dualToQuotient B) (quotientToDual B)
        from quotientDual_left_inv B),
      Function.RightInverse.surjective (show Function.RightInverse (dualToQuotient B) (quotientToDual B)
        from quotientDual_right_inv B)⟩

variable (R : Type) [CommRing R]

/-- The literal commutative presentation R[c][z]/(z²). The inner variable is c and the outer is z. -/
abbrev PaperCohomologyPresentation := SquareQuotient (Polynomial R)

def presentationZ : PaperCohomologyPresentation R :=
  Ideal.Quotient.mk (squareIdeal (Polynomial R)) X

def presentationC : PaperCohomologyPresentation R :=
  Ideal.Quotient.mk (squareIdeal (Polynomial R)) (C (X : R[X]))

def quotientModelEquiv : PaperCohomologyPresentation R ≃ₐ[R] CohomologyModel R :=
  (quotientDualEquiv (Polynomial R)).restrictScalars R

@[simp] theorem quotientModelEquiv_z : quotientModelEquiv R (presentationZ R)=DualNumber.eps := by
  change quotientToDual (Polynomial R) (Ideal.Quotient.mk _ X)=DualNumber.eps
  rw [quotientToDual_mk,aeval_X]

@[simp] theorem quotientModelEquiv_c : quotientModelEquiv R (presentationC R)=inl (X : R[X]) := by
  change quotientToDual (Polynomial R) (Ideal.Quotient.mk _ (C (X : R[X])))=inl (X : R[X])
  rw [quotientToDual_mk,aeval_C]
  rfl

/-- Mao–Lu Proposition 2.1, with a literal two-variable polynomial quotient as source. -/
def proposition2_1 : PaperCohomologyPresentation R ≃ₐ[R] CohomologyRing (data1 R) :=
  (quotientModelEquiv R).trans (cohomologyModelEquiv1 R)

/-- Mao–Lu Proposition 3.1, with the paper's actual A₂ differential in the target. -/
def proposition3_1 : PaperCohomologyPresentation R ≃ₐ[R] CohomologyRing (data2 R) :=
  (quotientModelEquiv R).trans (cohomologyModelEquiv2 R)

@[simp] theorem proposition2_1_z : proposition2_1 R (presentationZ R)=zClass (generators1 R) := by
  change modelToCohomology (generators1 R) (quotientModelEquiv R (presentationZ R))=_
  rw [quotientModelEquiv_z,modelToCohomology_eps]

@[simp] theorem proposition2_1_c : proposition2_1 R (presentationC R)=cClass (generators1 R) := by
  change modelToCohomology (generators1 R) (quotientModelEquiv R (presentationC R))=_
  rw [quotientModelEquiv_c,modelToCohomology_inl,aeval_X]

@[simp] theorem proposition3_1_z : proposition3_1 R (presentationZ R)=zClass (generators2 R) := by
  change modelToCohomology (generators2 R) (quotientModelEquiv R (presentationZ R))=_
  rw [quotientModelEquiv_z,modelToCohomology_eps]

@[simp] theorem proposition3_1_c : proposition3_1 R (presentationC R)=cClass (generators2 R) := by
  change modelToCohomology (generators2 R) (quotientModelEquiv R (presentationC R))=_
  rw [quotientModelEquiv_c,modelToCohomology_inl,aeval_X]

end
end MaoLuDG

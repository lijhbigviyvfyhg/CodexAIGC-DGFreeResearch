import MaoLuDG.PresentationMap

namespace MaoLuDG
open Polynomial TrivSqZeroExt Matrix
noncomputable section
variable {R : Type} [CommRing R]

def polynomialMatrix (n : ℕ) : R[X] →ₐ[R] DetectMatrix R :=
  (IsScalarTower.toAlgHom R (R[X]) (DetectMatrix R)).comp (expand R n)

theorem detectZ_square : detectZ R*detectZ R=0 := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [detectZ,Matrix.mul_apply,Fin.sum_univ_two]

theorem detectZ_commute_polynomialMatrix (n : ℕ) (p : R[X]) : Commute (detectZ R) (polynomialMatrix n p) :=
  (Algebra.commute_algebraMap_right (expand R n p) (detectZ R))

def modelMatrix (n : ℕ) : CohomologyModel R →ₐ[R] DetectMatrix R :=
  DualNumber.lift ⟨(polynomialMatrix n,detectZ R),detectZ_square,detectZ_commute_polynomialMatrix n⟩

@[simp] theorem modelMatrix_inl_X (n : ℕ) : modelMatrix (R:=R) n (inl X)=
    algebraMap (R[X]) (DetectMatrix R) (X^n) := by
  simp [modelMatrix,polynomialMatrix]

@[simp] theorem modelMatrix_eps (n : ℕ) :
    modelMatrix (R:=R) n (DualNumber.eps : CohomologyModel R)=detectZ R := DualNumber.lift_apply_eps _

theorem modelMatrix_entry00 (n : ℕ) (p : CohomologyModel R) :
    modelMatrix n p 0 0=expand R n p.fst := by
  rw [modelMatrix,DualNumber.lift_apply_apply]
  simp [polynomialMatrix,detectZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.algebraMap_eq_diagonal]

theorem modelMatrix_entry01 (n : ℕ) (p : CohomologyModel R) :
    modelMatrix n p 0 1=expand R n p.snd := by
  rw [modelMatrix,DualNumber.lift_apply_apply]
  simp [polynomialMatrix,detectZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.algebraMap_eq_diagonal]

theorem modelMatrix_injective {n : ℕ} (hn : 0<n) : Function.Injective (modelMatrix (R:=R) n) := by
  intro p q h
  apply TrivSqZeroExt.ext
  · apply Polynomial.expand_injective hn
    simpa only [modelMatrix_entry00] using congrArg (fun m : DetectMatrix R => m 0 0) h
  · apply Polynomial.expand_injective hn
    simpa only [modelMatrix_entry01] using congrArg (fun m : DetectMatrix R => m 0 1) h

theorem detector_comp_presentation {D : DGData R} (G : CycleGenerators D)
    (f : PaperAlgebra R →ₐ[R] DetectMatrix R) (hf : ∀ x, f (D.d x)=0) (n : ℕ)
    (hc : f G.c=algebraMap (R[X]) (DetectMatrix R) (X^n)) (hz : f (gen R 2)=detectZ R) :
    (cohomologyDetector D f hf).comp (modelToCohomology G)=modelMatrix (R:=R) n := by
  have hpoly : ((cohomologyDetector D f hf).comp (modelToCohomology G)).comp (inlAlgHom R (R[X]) (R[X]))=
      (modelMatrix (R:=R) n).comp (inlAlgHom R (R[X]) (R[X])) := by
    apply Polynomial.algHom_ext
    change cohomologyDetector D f hf (modelToCohomology G (inl X))=modelMatrix n (inl X)
    rw [modelToCohomology_inl,aeval_X,cClass,cohomologyDetector_class,hc,modelMatrix_inl_X]
  have heps : cohomologyDetector D f hf (modelToCohomology G (DualNumber.eps : CohomologyModel R))=
      modelMatrix n (DualNumber.eps : CohomologyModel R)
      := by rw [modelToCohomology_eps,zClass,cohomologyDetector_class,hz,modelMatrix_eps]
  apply TrivSqZeroExt.algHom_ext' hpoly
  apply LinearMap.ext
  intro p
  change ((cohomologyDetector D f hf).comp (modelToCohomology G)) (inr p)=modelMatrix n (inr p)
  have hr : (inr p : CohomologyModel R)=inl p*(DualNumber.eps : CohomologyModel R) := by
    change (inr p : CohomologyModel R)=inl p*inr (1:R[X])
    rw [inl_mul_inr,smul_eq_mul,mul_one]
  rw [hr,map_mul,map_mul,show ((cohomologyDetector D f hf).comp (modelToCohomology G)) (inl p)=
    modelMatrix n (inl p) from DFunLike.congr_fun hpoly p]
  rw [show ((cohomologyDetector D f hf).comp (modelToCohomology G)) (DualNumber.eps : CohomologyModel R)=
    modelMatrix n (DualNumber.eps : CohomologyModel R) from heps]

theorem modelToCohomology_injective1 : Function.Injective (modelToCohomology (generators1 R)) := by
  have hc : (cohomologyDetector (data1 R) (detector1 R) detector1_d).comp
      (modelToCohomology (generators1 R))=modelMatrix (R:=R) 1 :=
    detector_comp_presentation _ _ _ 1 (by simpa [generators1] using detector1_cycle (R:=R)) detector1_gen2
  intro p q h
  apply modelMatrix_injective (by decide : 0<1)
  rw [← hc]
  exact congrArg (cohomologyDetector (data1 R) (detector1 R) detector1_d) h

theorem modelToCohomology_injective2 : Function.Injective (modelToCohomology (generators2 R)) := by
  have hc : (cohomologyDetector (data2 R) (detector2 R) detector2_d).comp
      (modelToCohomology (generators2 R))=modelMatrix (R:=R) 2 :=
    detector_comp_presentation _ _ _ 2 detector2_cycle detector2_gen2
  intro p q h
  apply modelMatrix_injective (by decide : 0<2)
  rw [← hc]
  exact congrArg (cohomologyDetector (data2 R) (detector2 R) detector2_d) h

end
end MaoLuDG

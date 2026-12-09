import MaoLuDG.HomogeneousCycles
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Expand

namespace MaoLuDG
open Polynomial TrivSqZeroExt
noncomputable section
variable {R : Type} [CommRing R]

structure CycleGenerators (D : DGData R) where
  c : PaperAlgebra R
  c_closed : D.d c=0
  z_closed : D.d (gen R 2)=0
  square_boundary : ∃ v, D.d v=gen R 2*gen R 2
  commutator_boundary : ∃ v, D.d v=gen R 2*c-c*gen R 2

def generators1 (R : Type) [CommRing R] : CycleGenerators (data1 R) where
  c := cycle1 R
  c_closed := cycle1_closed
  z_closed := d1_gen2
  square_boundary := ⟨gen R 0,d1_gen0⟩
  commutator_boundary := ⟨gen R 0*gen R 0,by
    change d1 R (gen R 0*gen R 0)=_
    rw [d1_gen_mul,d1_gen0]
    simp only [cycle1,mul_add,add_mul,mul_assoc]
    noncomm_ring⟩

def generators2 (R : Type) [CommRing R] : CycleGenerators (data2 R) where
  c := cycle2 R
  c_closed := cycle2_closed
  z_closed := d2_gen2
  square_boundary := ⟨gen R 0,d2_gen0⟩
  commutator_boundary := ⟨gen R 0*gen R 1+gen R 1*gen R 0,by
    change d2 R (gen R 0*gen R 1+gen R 1*gen R 0)=_
    rw [map_add,d2_gen_mul,d2_gen_mul,d2_gen0,d2_gen1]
    simp only [cycle2,mul_add,add_mul,mul_assoc]
    noncomm_ring⟩

variable {D : DGData R} (G : CycleGenerators D)

def zClass : CohomologyRing D := closedClass D (gen R 2) G.z_closed
def cClass : CohomologyRing D := closedClass D G.c G.c_closed

theorem zClass_square : zClass G*zClass G=0 := by
  rw [zClass,← closedClass_mul]
  apply (closedClass_eq_zero_iff D _ _).mpr
  exact G.square_boundary

theorem zClass_commute_cClass : Commute (zClass G) (cClass G) := by
  change zClass G*cClass G=cClass G*zClass G
  rw [zClass,cClass,← closedClass_mul,← closedClass_mul]
  apply (closedClass_eq_iff D _ _ _ _).mpr
  exact G.commutator_boundary

theorem commute_aeval {A : Type} [Ring A] [Algebra R A] {z c : A} (h : Commute z c) (p : R[X]) :
    Commute z (aeval c p) := by
  induction p using Polynomial.induction_on with
  | C r => simpa using (Algebra.commute_algebraMap_right r z)
  | add p q hp hq => simpa using hp.add_right hq
  | monomial n r _ =>
    rw [map_mul,map_pow,aeval_C,aeval_X]
    exact (Algebra.commute_algebraMap_right r z).mul_right (h.pow_right (n+1))

/-- The standard commutative ring R[c][ε], with ε²=0. -/
abbrev CohomologyModel (R : Type) [CommRing R] := DualNumber (Polynomial R)

def modelToCohomology : CohomologyModel R →ₐ[R] CohomologyRing D :=
  DualNumber.lift ⟨(aeval (cClass G),zClass G),zClass_square G,
    commute_aeval (zClass_commute_cClass G)⟩

theorem modelToCohomology_apply (p : CohomologyModel R) :
    modelToCohomology G p=aeval (cClass G) p.fst+aeval (cClass G) p.snd*zClass G := rfl

@[simp] theorem modelToCohomology_inl (p : R[X]) :
    modelToCohomology G (inl p)=aeval (cClass G) p := DualNumber.lift_apply_inl _ _

@[simp] theorem modelToCohomology_eps :
    modelToCohomology G (DualNumber.eps : CohomologyModel R)=zClass G := DualNumber.lift_apply_eps _

theorem modelToCohomology_even (r : R) (m : ℕ) :
    modelToCohomology G (inl (monomial m r))=r • cClass G^m := by
  simp [Algebra.smul_def]

theorem modelToCohomology_odd (r : R) (m : ℕ) :
    modelToCohomology G (inr (monomial m r))=r • (zClass G*cClass G^m) := by
  rw [modelToCohomology_apply]
  simp only [fst_inr,snd_inr,map_zero,zero_add,aeval_monomial]
  rw [mul_assoc,← Algebra.smul_def,(zClass_commute_cClass G).pow_right m |>.eq]

def cohomologyDetector (D : DGData R) {A : Type} [Ring A] [Algebra R A]
    (f : PaperAlgebra R →ₐ[R] A) (hf : ∀ x, f (D.d x)=0) : CohomologyRing D →ₐ[R] A :=
  Ideal.Quotient.liftₐ (boundaryIdeal D) (f.comp (cyclesAlgebra D).val) (by
    rintro x ⟨v,hv⟩
    change f x.val=0
    rw [← hv,hf])

@[simp] theorem cohomologyDetector_class (D : DGData R) {A : Type} [Ring A] [Algebra R A]
    (f : PaperAlgebra R →ₐ[R] A) (hf : ∀ x, f (D.d x)=0)
    (x : PaperAlgebra R) (hx : D.d x=0) :
    cohomologyDetector D f hf (closedClass D x hx)=f x := rfl

end
end MaoLuDG

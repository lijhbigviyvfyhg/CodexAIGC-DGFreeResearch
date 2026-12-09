import MaoLuExt.ZGrading
import DGAlgebra.GradedAction

namespace MaoLuExt
open MaoLuDG MaoLuResolution CategoryTheory HomologicalComplex
noncomputable section
variable {R : Type} [CommRing R]

/-- A square-zero homogeneous differential on an actual graded submodule family. -/
structure GradedDifferential (V : Type) [AddCommGroup V] [Module R V]
    (P : ℤ → Submodule R V) where
  delta : V →ₗ[R] V
  square : ∀ v, delta (delta v)=0
  degree : ∀ q v, v ∈ P q → delta v ∈ P (q+1)

namespace GradedDifferential
variable {V : Type} [AddCommGroup V] [Module R V] {P : ℤ → Submodule R V}
    (T : GradedDifferential V P)

def d (p q : ℤ) : P p →ₗ[R] P q :=
  if h : p+1=q then
    {toFun := fun v => ⟨T.delta v,h ▸ T.degree p v v.property⟩
     map_add' _ _ := Subtype.ext (map_add _ _ _)
     map_smul' _ _ := Subtype.ext (map_smul _ _ _)} else 0

@[simp] theorem d_val (p : ℤ) (v : P p) : (T.d p (p+1) v).val=T.delta v := by
  simp [d]

def complex : CochainComplex (ModuleCat R) ℤ where
  X p := ModuleCat.of R (P p)
  d p q := ModuleCat.ofHom (T.d p q)
  shape p q h := by
    change ¬p+1=q at h
    simp only [d,dif_neg h]
    rfl
  d_comp_d' p q k hpq hqk := by
    change p+1=q at hpq
    change q+1=k at hqk
    subst q; subst k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (T.d (p+1) ((p+1)+1) (T.d p (p+1) v)).val=0
    rw [d_val,d_val]
    exact T.square v.val

end GradedDifferential

def algebraDifferential (D : DGData R) : GradedDifferential (A R) (zAlgPiece R) where
  delta := D.d
  square := D.square_zero
  degree _ _ := zDegree_d D

def vectorDifferential {D : DGData R} {n : ℕ} (S : FiniteSemiFree D n) :
    GradedDifferential (F R n) (zVectorPiece R n) where
  delta := S.delta
  square := S.square
  degree _ _ := zVector_delta S

abbrev algebraComplex (D : DGData R) := (algebraDifferential D).complex
abbrev vectorComplex {D : DGData R} {n : ℕ} (S : FiniteSemiFree D n) := (vectorDifferential S).complex

@[simp] theorem algebraComplex_d (D : DGData R) (p : ℤ) (a : zAlgPiece R p) :
    ((algebraComplex D).d p (p+1) a).val=D.d a := GradedDifferential.d_val _ p a
@[simp] theorem vectorComplex_d {D : DGData R} {n : ℕ} (S : FiniteSemiFree D n)
    (p : ℤ) (v : zVectorPiece R n p) :
    ((vectorComplex S).d p (p+1) v).val=S.delta v := GradedDifferential.d_val _ p v

end
end MaoLuExt

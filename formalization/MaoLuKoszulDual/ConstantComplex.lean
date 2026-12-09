import MaoLuDerivedTensor
import Mathlib.Algebra.Homology.ShortComplex.Homology

namespace MaoLuKoszulDual
open CategoryTheory HomologicalComplex DGAlgebra Limits
noncomputable section
variable {R : Type} [CommRing R] (T : Type) [AddCommGroup T] [Module R T]

def zeroPiece (q : ℤ) : Submodule R T where
  carrier := {x | q≠0 → x=0}
  zero_mem' _ := rfl
  add_mem' hx hy h := by rw [hx h,hy h,add_zero]
  smul_mem' r _ hx h := by rw [hx h,smul_zero]

instance zeroPieceAddCommGroup (q : ℤ) : AddCommGroup (zeroPiece (R:=R) T q) :=
  Submodule.addCommGroup _

theorem zeroPiece_eq_zero (q : ℤ) (hq : q≠0) (x : zeroPiece (R:=R) T q) : x=0 :=
  Subtype.ext (x.property hq)

def constantComplex : Complex R where
  X q := ModuleCat.of R (zeroPiece (R:=R) T q)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

@[simp] theorem constantComplex_d (p q : ℤ) : (constantComplex (R:=R) T).d p q=0 := rfl

def zeroPieceIso : (constantComplex (R:=R) T).X 0 ≅ ModuleCat.of R T where
  hom := ModuleCat.ofHom (zeroPiece (R:=R) T 0).subtype
  inv := ModuleCat.ofHom {
    toFun x := ⟨x,by intro h; exact (h rfl).elim⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  inv_hom_id := rfl

theorem constantComplex_exact_nonzero (q : ℤ) (hq : q≠0) : (constantComplex (R:=R) T).ExactAt q := by
  rw [(constantComplex (R:=R) T).exactAt_iff' (q-1) q (q+1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro x _
  exact ⟨0,(zeroPiece_eq_zero T q hq x).symm⟩

def constantHomologyIso (q : ℤ) : (constantComplex (R:=R) T).homology q ≅
    (constantComplex (R:=R) T).X q :=
  (ShortComplex.HomologyData.ofZeros ((constantComplex (R:=R) T).sc q) rfl rfl).left.homologyIso

def constantHomologyZeroIso : (constantComplex (R:=R) T).homology 0 ≅ ModuleCat.of R T :=
  constantHomologyIso T 0 ≪≫ zeroPieceIso T

end
end MaoLuKoszulDual

import MaoLuCY.RightCoordinates
import Mathlib.Data.Fin.Rev

namespace MaoLuCY
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def flipComponent (A : DGAlgebra.Algebra R) (q : ℤ) :
    (enveloping A A).X.X q ≃ₗ[R] (enveloping A A).X.X q where
  toFun := (braidMap A.X A.X).f q
  invFun := (braidMap A.X A.X).f q
  left_inv x := congrArg (fun f : A.X ⊗ A.X ⟶ A.X ⊗ A.X => f.f q x)
    (braidMap_involutive A.X A.X)
  right_inv x := congrArg (fun f : A.X ⊗ A.X ⟶ A.X ⊗ A.X => f.f q x)
    (braidMap_involutive A.X A.X)
  map_add' x y := map_add _ x y
  map_smul' s x := map_smul _ s x

@[simp] theorem flipComponent_apply (A : DGAlgebra.Algebra R) (q : ℤ)
    (x : (enveloping A A).X.X q) : flipComponent A q x=(braidMap A.X A.X).f q x := rfl

def reverseFlip (A : DGAlgebra.Algebra R) (n : ℕ) (q : ℤ) :
    (Fin n → (enveloping A A).X.X q) ≃ₗ[R] (Fin n → (enveloping A A).X.X q) where
  toFun v j := flipComponent A q (v j.rev)
  invFun v j := (flipComponent A q).symm (v j.rev)
  left_inv v := by funext j; simp only [Fin.rev_rev,LinearEquiv.symm_apply_apply]
  right_inv v := by funext j; simp only [Fin.rev_rev,LinearEquiv.apply_symm_apply]
  map_add' x y := by funext j; exact map_add _ _ _
  map_smul' s x := by funext j; exact map_smul _ _ _

def finiteDualLinearEquiv (A : DGAlgebra.Algebra R) {n : ℕ}
    (S : FiniteCellData (enveloping A A) n) (q : ℤ) :
    (Fin n → (enveloping A A).X.X q) ≃ₗ[R]
      aLinearCochains S.source (regularModule (enveloping A A)) q :=
  (reverseFlip A n q).trans (S.homBasisEquiv (regularModule (enveloping A A)) q).symm

@[simp] theorem finiteDualLinearEquiv_evaluate (A : DGAlgebra.Algebra R) {n : ℕ}
    (S : FiniteCellData (enveloping A A) n) (q : ℤ)
    (v : Fin n → (enveloping A A).X.X q) (j : Fin n) :
    S.evaluateBasis (regularModule (enveloping A A)) q (finiteDualLinearEquiv A S q v) j=
      (braidMap A.X A.X).f q (v j.rev) := by
  change (S.homBasisEquiv (regularModule (enveloping A A)) q)
    ((S.homBasisEquiv (regularModule (enveloping A A)) q).symm (reverseFlip A n q v)) j=_
  exact congrFun ((S.homBasisEquiv (regularModule (enveloping A A)) q).apply_symm_apply
    (reverseFlip A n q v)) j

end
end MaoLuCY

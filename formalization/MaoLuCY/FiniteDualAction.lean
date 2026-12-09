import MaoLuCY.FlipCoordinates

namespace MaoLuCY
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 250000

theorem finiteCell_action_coordinate {E : DGAlgebra.Algebra R} {n : ℕ}
    (S : FiniteCellData E n) (i p q : ℤ) (h : i+p=q)
    (a : E.X.X i) (v : Fin n → E.X.X p) (j : Fin n) :
    homogeneousAction S.source i p q h a v j=mulElem E i p q h a (v j) := by
  change (TensorProduct.curry (actionComponent
    (twistModule (regularVectorModule E n) S.perturbation S.mc) i p q h).hom a v) j=_
  rw [twistModule_actionComponent,regularVectorModule_actionComponent]
  rfl

theorem finiteCellRight_elem_coordinate (A : DGAlgebra.Algebra R) {n : ℕ}
    (S : FiniteCellData (enveloping A A) n) (p i q : ℤ) (h : p+i=q)
    (v : Fin n → (enveloping A A).X.X p) (b : (enveloping A A).X.X i) (j : Fin n) :
    rightElem ((envelopingRightFunctor A).obj S.source) p i q h v b j=
      (p*i).negOnePow • mulElem (enveloping A A) i p q (by omega)
        ((braidMap A.X A.X).f i b) (v j) := by
  have he := congrArg (fun w : Fin n → (enveloping A A).X.X q => w j)
    (envelopingRight_elem A S.source p i q h v b)
  change rightElem ((envelopingRightFunctor A).obj S.source) p i q h v b j=
    (p*i).negOnePow • (homogeneousAction S.source i p q (by omega)
      ((braidMap A.X A.X).f i b) v j) at he
  rw [finiteCell_action_coordinate] at he
  exact he

theorem flip_twice (A : DGAlgebra.Algebra R) (q : ℤ) (b : (enveloping A A).X.X q) :
    (braidMap A.X A.X).f q ((braidMap A.X A.X).f q b)=b :=
  congrArg (fun f : A.X ⊗ A.X ⟶ A.X ⊗ A.X => f.f q b) (braidMap_involutive A.X A.X)

/-- The antidiagonal duality preserves the actual full right enveloping action. -/
theorem finiteDualLinear_right (A : DGAlgebra.Algebra R) {n : ℕ}
    (S : FiniteCellData (enveloping A A) n) (p i q : ℤ) (h : p+i=q)
    (v : Fin n → (enveloping A A).X.X p) (b : (enveloping A A).X.X i) :
    finiteDualLinearEquiv A S q
        (rightElem ((envelopingRightFunctor A).obj S.source) p i q h v b)=
      rightElem (homRightModule (Bimod.regular (enveloping A A)) S.source)
        p i q h (finiteDualLinearEquiv A S p v) b := by
  apply (S.homBasisEquiv (regularModule (enveloping A A)) q).injective
  funext j
  change S.evaluateBasis (regularModule (enveloping A A)) q
      (finiteDualLinearEquiv A S q
        (rightElem ((envelopingRightFunctor A).obj S.source) p i q h v b)) j=
    S.evaluateBasis (regularModule (enveloping A A)) q
      (rightElem (homRightModule (Bimod.regular (enveloping A A)) S.source)
        p i q h (finiteDualLinearEquiv A S p v) b) j
  rw [finiteDualLinearEquiv_evaluate,finiteHom_right_evaluate,finiteDualLinearEquiv_evaluate]
  rw [finiteCellRight_elem_coordinate,module_map_units,envelopingFlip_mulElem,flip_twice]
  rw [smul_smul,mul_comm i p,Int.units_mul_self,one_smul]

end
end MaoLuCY

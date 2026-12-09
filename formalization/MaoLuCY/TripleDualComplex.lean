import MaoLuCY.DualDifferential

namespace MaoLuCY
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 250000

theorem tripleDualLinear_comm (A : DGAlgebra.Algebra R) (c : MaurerTriple A)
    (q : ℤ) (v : Fin 4 → (enveloping A A).X.X q) :
    moduleHomDifferential (tripleCellData (envelopingMaurerTriple c)).source
        (regularModule (enveloping A A)) q (q+1)
        (finiteDualLinearEquiv A (tripleCellData (envelopingMaurerTriple c)) q v)=
      finiteDualLinearEquiv A (tripleCellData (envelopingMaurerTriple c)) (q+1)
        ((tripleCellData (envelopingMaurerTriple c)).source.X.d q (q+1) v) := by
  apply ((tripleCellData (envelopingMaurerTriple c)).homBasisEquiv (regularModule (enveloping A A)) (q+1)).injective
  funext j
  change (tripleCellData (envelopingMaurerTriple c)).evaluateBasis (regularModule (enveloping A A)) (q+1)
    (moduleHomDifferential _ _ q (q+1) (finiteDualLinearEquiv A _ q v)) j=
    (tripleCellData (envelopingMaurerTriple c)).evaluateBasis (regularModule (enveloping A A)) (q+1)
      (finiteDualLinearEquiv A (tripleCellData (envelopingMaurerTriple c)) (q+1)
        ((tripleCellData (envelopingMaurerTriple c)).source.X.d q (q+1) v)) j
  have heval (r : ℤ) (w : Fin 4 → (enveloping A A).X.X r) :
      (tripleCellData (envelopingMaurerTriple c)).evaluateBasis (regularModule (enveloping A A)) r
        (finiteDualLinearEquiv A (tripleCellData (envelopingMaurerTriple c)) r w)=
        fun j => (braidMap A.X A.X).f r (w j.rev) := by
    funext j
    exact finiteDualLinearEquiv_evaluate A _ r w j
  rw [tripleHom_d_evaluate,heval,heval]
  dsimp only
  rw [tripleSource_d (envelopingMaurerTriple c) q v j.rev]
  fin_cases j <;> simp [envelopingMaurerTriple,envelopingMaurerPair,Fin.rev,map_add,sub_eq_add_neg]
  · exact (flip_d A q (v 3)).symm
  · exact congrArg₂ (fun x y : (A.X ⊗ A.X).X (q+1) => x+y)
      (flip_d A q (v 2)).symm (flip_regularRightOperator_odd A c.z q (v 3)).symm
  · exact congrArg₂ (fun x y : (A.X ⊗ A.X).X (q+1) => x+y)
      (flip_d A q (v 1)).symm
      (congrArg₂ (fun x y : (A.X ⊗ A.X).X (q+1) => x+y)
        (flip_regularRightOperator_odd A c.z q (v 2)).symm
        (flip_regularRightOperator_odd A c.a q (v 3)).symm)
  · simpa only [add_assoc] using
      congrArg₂ (fun x y : (A.X ⊗ A.X).X (q+1) => x+y) (flip_d A q (v 0)).symm
        (congrArg₂ (fun x y : (A.X ⊗ A.X).X (q+1) => x+y)
          (congrArg₂ (fun x y : (A.X ⊗ A.X).X (q+1) => x+y)
            (flip_regularRightOperator_odd A c.z q (v 1)).symm
            (flip_regularRightOperator_odd A c.a q (v 2)).symm)
          (flip_regularRightOperator_odd A c.b q (v 3)).symm)

/-- The actual complex isomorphism for the four-cell diagonal model and its full internal Hom. -/
def tripleDualComplexIso (A : DGAlgebra.Algebra R) (c : MaurerTriple A) :
    (tripleCellData (envelopingMaurerTriple c)).source.X ≅
      (homRightModule (Bimod.regular (enveloping A A))
        (tripleCellData (envelopingMaurerTriple c)).source).X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (finiteDualLinearEquiv A (tripleCellData (envelopingMaurerTriple c)) q).toModuleIso)
    (by
      intro p q hpq
      change p+1=q at hpq
      subst q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      exact tripleDualLinear_comm A c p v)

end
end MaoLuCY

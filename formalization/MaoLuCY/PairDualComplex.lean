import MaoLuCY.DualDifferential

namespace MaoLuCY
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 250000

theorem pairDualLinear_comm (A : DGAlgebra.Algebra R) (c : MaurerPair A)
    (q : ℤ) (v : Fin 3 → (enveloping A A).X.X q) :
    moduleHomDifferential (pairCellData (envelopingMaurerPair c)).source
        (regularModule (enveloping A A)) q (q+1)
        (finiteDualLinearEquiv A (pairCellData (envelopingMaurerPair c)) q v)=
      finiteDualLinearEquiv A (pairCellData (envelopingMaurerPair c)) (q+1)
        ((pairCellData (envelopingMaurerPair c)).source.X.d q (q+1) v) := by
  apply ((pairCellData (envelopingMaurerPair c)).homBasisEquiv (regularModule (enveloping A A)) (q+1)).injective
  funext j
  change (pairCellData (envelopingMaurerPair c)).evaluateBasis (regularModule (enveloping A A)) (q+1)
    (moduleHomDifferential _ _ q (q+1) (finiteDualLinearEquiv A _ q v)) j=
    (pairCellData (envelopingMaurerPair c)).evaluateBasis (regularModule (enveloping A A)) (q+1)
      (finiteDualLinearEquiv A (pairCellData (envelopingMaurerPair c)) (q+1)
        ((pairCellData (envelopingMaurerPair c)).source.X.d q (q+1) v)) j
  have heval (r : ℤ) (w : Fin 3 → (enveloping A A).X.X r) :
      (pairCellData (envelopingMaurerPair c)).evaluateBasis (regularModule (enveloping A A)) r
        (finiteDualLinearEquiv A (pairCellData (envelopingMaurerPair c)) r w)=
        fun j => (braidMap A.X A.X).f r (w j.rev) := by
    funext j
    exact finiteDualLinearEquiv_evaluate A _ r w j
  rw [pairHom_d_evaluate,heval,heval]
  dsimp only
  rw [pairSource_d (envelopingMaurerPair c) q v j.rev]
  fin_cases j <;> simp [envelopingMaurerPair,Fin.rev,map_add,sub_eq_add_neg]
  · exact (flip_d A q (v 2)).symm
  · exact congrArg₂ (fun x y : (A.X ⊗ A.X).X (q+1) => x+y)
      (flip_d A q (v 1)).symm (flip_regularRightOperator_odd A c.z q (v 2)).symm
  · exact congrArg₂ (fun x y : (A.X ⊗ A.X).X (q+1) => x+y)
      (flip_d A q (v 0)).symm
      (congrArg₂ (fun x y : (A.X ⊗ A.X).X (q+1) => x+y)
        (flip_regularRightOperator_odd A c.z q (v 1)).symm
        (flip_regularRightOperator_odd A c.a q (v 2)).symm)

/-- The actual complex isomorphism for the three-cell diagonal model and its full internal Hom. -/
def pairDualComplexIso (A : DGAlgebra.Algebra R) (c : MaurerPair A) :
    (pairCellData (envelopingMaurerPair c)).source.X ≅
      (homRightModule (Bimod.regular (enveloping A A))
        (pairCellData (envelopingMaurerPair c)).source).X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (finiteDualLinearEquiv A (pairCellData (envelopingMaurerPair c)) q).toModuleIso)
    (by
      intro p q hpq
      change p+1=q at hpq
      subst q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      exact pairDualLinear_comm A c p v)

end
end MaoLuCY

import MaoLuKoszulBimodules.CoinducedComponents

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex MaoLuDG MaoLuResolution MaoLuExt DGAlgebra
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def restrictedAlgebraLinearEquiv :
    (ModuleCat.restrictScalars (algebraMap k E)).obj (ModuleCat.of E E)≃ₗ[k]E where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := (Algebra.smul_def r (show E from x)).symm

def coinducedFunctionEquiv (M : ModuleCat.{0} k) :
    (ModuleCat.coextendScalars (algebraMap k E)).obj M≃(E→ₗ[k]M) :=
  (LinearEquiv.arrowCongr (restrictedAlgebraLinearEquiv (k := k) (E := E))
    (LinearEquiv.refl k M)).toEquiv

theorem coinducedFunctionEquiv_apply (M : ModuleCat.{0} k)
    (f : (ModuleCat.coextendScalars (algebraMap k E)).obj M) (e : E) :
    coinducedFunctionEquiv M f e=f e := rfl

theorem resolutionCoinduced_bijective_of_basis [Nontrivial k]
    (S : FiniteSemiFree D n) (φ : Truncated k n→ₐ[k]zeroEnd S) (i : Fin n) (q : ℤ)
    (hb : ∀ (v : (resolutionOrdinaryComplex S φ).X q) (j : Fin n),
      (resolutionCoinduced S φ i q v (truncatedBasis k n j)).val=v.val j) :
    Function.Bijective (resolutionCoinduced S φ i q) := by
  constructor
  · intro v w hvw
    apply Subtype.ext
    funext j
    exact (hb v j).symm.trans
      ((congrArg (fun f => (f (truncatedBasis k n j)).val) hvw).trans (hb w j))
  · intro f
    let v : zVectorPiece k n q := ⟨fun j => (f (truncatedBasis k n j)).val,
      fun j => (f (truncatedBasis k n j)).property⟩
    refine ⟨v,?_⟩
    apply (coinducedFunctionEquiv (k := k) (E := Truncated k n)
      (ModuleCat.of k (zAlgPiece k q))).injective
    apply (truncatedBasis k n).ext
    intro j
    apply Subtype.ext
    exact hb v j

end
end MaoLuKoszulBimodules

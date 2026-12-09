import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Embedding.CochainComplex

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {C : Type*} [Category C] [Preadditive C]
variable {K N : CochainComplex C ℤ} (p : ℤ)

theorem dependentFamily_heq {ι κ : Type*} {T : ι→κ→Sort*} (F : ∀ i j, T i j)
    {i i' : ι} {j j' : κ} (hi : i=i') (hj : j=j') : HEq (F i j) (F i' j') := by
  cases hi
  cases hj
  rfl

def halfLineHomotopyMap
    {f g : K⟶N} (h : Homotopy (restrictionMap f (ComplexShape.embeddingUpIntLE p))
      (restrictionMap g (ComplexShape.embeddingUpIntLE p))) (i j : ℤ) : K.X i⟶N.X j := by
  classical
  exact if hi : i≤p then if hj : j≤p then
    (K.XIsoOfEq (show i=p-((p-i).toNat : ℤ) from by omega)).hom ≫
      h.hom (p-i).toNat (p-j).toNat ≫
      (N.XIsoOfEq (show p-((p-j).toNat : ℤ)=j from by omega)).hom
    else 0 else 0

theorem halfLineHomotopyMap_on
    {f g : K⟶N} (h : Homotopy (restrictionMap f (ComplexShape.embeddingUpIntLE p))
      (restrictionMap g (ComplexShape.embeddingUpIntLE p))) (n m : ℕ) :
    halfLineHomotopyMap p h (p-(n : ℤ)) (p-(m : ℤ))=h.hom n m := by
  simp only [halfLineHomotopyMap, dif_pos (show p-(n : ℤ)≤p from by omega),
    dif_pos (show p-(m : ℤ)≤p from by omega)]
  symm
  dsimp only [XIsoOfEq,eqToIso]
  apply (conj_eqToHom_iff_heq' _ _ _ _).mpr
  exact dependentFamily_heq h.hom (by omega) (by omega)

end
end MaoLuRetracts

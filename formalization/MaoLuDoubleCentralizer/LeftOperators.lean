import MaoLuKoszulBimodules

namespace MaoLuDoubleCentralizer
open Module CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuConstantModules MaoLuKoszulBimodules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

theorem cochain_interchange_of_zero {K : Complex k} {i r t : ℤ} (hi : i+r=t)
    (f : Cochain K K r) (g : Cochain K K i) (hg : g=0) :
    g.comp f hi=(r*i).negOnePow • f.comp g (by omega) := by
  rw [hg]
  simp

theorem resolutionLeftOperator_linear (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (r : ℤ) (a : zAlgPiece k r) :
    IsALinear (M := resolutionExtModule S φ) (N := resolutionExtModule S φ)
      (actionCochain (vectorModule S) r a) := by
  intro i t hi b
  by_cases hi0 : i=0
  · subst i
    simp only [mul_zero,Int.negOnePow_zero,one_smul]
    apply Cochain.ext
    intro p q hpq
    rw [Cochain.comp_v _ _ hi p p q (by omega) (by omega),
      Cochain.comp_v _ _ (by omega) p q q (by omega) (by omega)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change homogeneousAction (vectorModule S) r p q (by omega) a
        (scalarLinear (resolutionExtModule S φ) p b.val m)=
      scalarLinear (resolutionExtModule S φ) q b.val
        (homogeneousAction (vectorModule S) r p q (by omega) a m)
    exact (congrArg (homogeneousAction (vectorModule S) r p q (by omega) a)
      (resolutionExt_left_element S φ p b.val m)).trans
      ((resolutionScalar_left_action S φ r p q (by omega) b.val a m).symm.trans
        (resolutionExt_left_element S φ q b.val
          (homogeneousAction (vectorModule S) r p q (by omega) a m)).symm)
  · have hb : b=0 := zeroPiece_eq_zero E i hi0 b
    subst b
    exact cochain_interchange_of_zero hi (actionCochain (vectorModule S) r a)
      (actionCochain (resolutionExtModule S φ) i 0)
      (constantActionCochain_zero (resolutionExtModule S φ) i)

def resolutionLeftOperator (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (r : ℤ) (a : zAlgPiece k r) :
    aLinearCochains (resolutionExtModule S φ) (resolutionExtModule S φ) r :=
  ⟨actionCochain (vectorModule S) r a,resolutionLeftOperator_linear S φ r a⟩

theorem resolutionLeftOperator_d (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (r : ℤ) (a : zAlgPiece k r) :
    moduleHomDifferential (resolutionExtModule S φ) (resolutionExtModule S φ) r (r+1)
      (resolutionLeftOperator S φ r a)=
      resolutionLeftOperator S φ (r+1) ((dgAlgebra D).X.d r (r+1) a) := by
  apply Subtype.ext
  exact actionCochain_δ (vectorModule S) r a

theorem resolutionLeftOperator_add (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (r : ℤ) (a b : zAlgPiece k r) :
    resolutionLeftOperator S φ r (a+b)=resolutionLeftOperator S φ r a+resolutionLeftOperator S φ r b := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change homogeneousAction (vectorModule S) r p q (by omega) (a+b) m=
    homogeneousAction (vectorModule S) r p q (by omega) a m+
      homogeneousAction (vectorModule S) r p q (by omega) b m
  simp only [map_add,LinearMap.add_apply]

theorem resolutionLeftOperator_smul (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (r : ℤ) (c : k) (a : zAlgPiece k r) :
    resolutionLeftOperator S φ r (c • a)=c • resolutionLeftOperator S φ r a := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change homogeneousAction (vectorModule S) r p q (by omega) (c • a) m=
    c • homogeneousAction (vectorModule S) r p q (by omega) a m
  simp only [map_smul,LinearMap.smul_apply]

end
end MaoLuDoubleCentralizer

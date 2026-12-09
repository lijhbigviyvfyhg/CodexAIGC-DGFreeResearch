import MaoLuDoubleCentralizer.HomFromResidue
import MaoLuDoubleCentralizer.ShiftKernel

namespace MaoLuDoubleCentralizer
open Module CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuConstantModules MaoLuKoszulBimodules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

theorem residueCochain_scalar (ψ : E→ₐ[k]k) {N : LeftModule (constantAlgebra (R := k) E)}
    {r : ℤ} (f : aLinearCochains (residueDGModule ψ) N r)
    (p q : ℤ) (hpq : p+r=q) (s : E) (v : trivialPiece k p) :
    f.val.v p q hpq (ψ s • v)=scalarLinear N q s (f.val.v p q hpq v) := by
  have hc := Cochain.congr_v (f.property 0 r (zero_add r) (scalarElement s)) p q hpq
  rw [Cochain.comp_v _ _ (zero_add r) p p q (by omega) hpq,
    Cochain.units_smul_v,
    Cochain.comp_v _ _ (by omega) p q q hpq (by omega)] at hc
  have he := congrArg (fun g : (residueDGModule ψ).X.X p⟶N.X.X q => g v) hc
  simp only [mul_zero,Int.negOnePow_zero,one_smul] at he
  change f.val.v p q hpq (scalarLinear (residueDGModule ψ) p s v)=
    scalarLinear N q s (f.val.v p q hpq v) at he
  exact (congrArg (fun x => f.val.v p q hpq x) (residueDG_scalar ψ p s v)).symm.trans he

theorem residueCochain_shift_zero (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (ψ : E→ₐ[k]k) (s : E) (hres : ψ s=0) (hs : (φ s).val=shift k n)
    (r : ℤ) (f : aLinearCochains (residueDGModule ψ) (resolutionExtModule S φ) r) :
    shift k n (cochainEvaluateResidueOne (vectorComplex S) r f.val).val=0 := by
  let v := cochainEvaluateResidueOne (vectorComplex S) r f.val
  have he := residueCochain_scalar ψ f 0 r (zero_add r) s residueOne
  change f.val.v 0 r (zero_add r) (ψ s • residueOne)=
    scalarLinear (resolutionExtModule S φ) r s v at he
  have hz : scalarLinear (resolutionExtModule S φ) r s v=0 :=
    he.symm.trans ((congrArg (fun x => f.val.v 0 r (zero_add r) x)
      (show ψ s • (residueOne (k := k))=0 by rw [hres,zero_smul])).trans
      ((f.val.v 0 r (zero_add r)).hom.map_zero))
  have hraw := congrArg Subtype.val ((resolutionExt_left_element S φ r s v).symm.trans hz)
  change (φ s).val v.val=0 at hraw
  rw [hs] at hraw
  exact hraw

end
end MaoLuDoubleCentralizer

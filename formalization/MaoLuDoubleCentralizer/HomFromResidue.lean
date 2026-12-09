import MaoLuKoszulBimodules

namespace MaoLuDoubleCentralizer
open Module CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulBimodules
noncomputable section
variable {k : Type} [CommRing k]

def residueOne : trivialPiece k 0 := ⟨1,fun h => (h rfl).elim⟩

theorem trivialPiece_scalarOne (v : trivialPiece k 0) : v=v.val • (residueOne (k := k)) := by
  apply Subtype.ext
  simp [residueOne]

def cochainEvaluateResidueOne (K : Complex k) (r : ℤ) :
    Cochain (MaoLuExt.trivialComplex k) K r→ₗ[k]K.X r where
  toFun f := f.v 0 r (zero_add r) residueOne
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cochainFromResidue_ext {K : Complex k} {r : ℤ}
    {f g : Cochain (MaoLuExt.trivialComplex k) K r}
    (h : cochainEvaluateResidueOne K r f=cochainEvaluateResidueOne K r g) : f=g := by
  apply Cochain.ext
  intro p q hpq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  by_cases hp : p=0
  · subst p
    have hq : q=r := by omega
    cases hq
    have hv := trivialPiece_scalarOne v
    exact (congrArg (fun x => f.v 0 r (zero_add r) x) hv).trans
      (((f.v 0 r (zero_add r)).hom.map_smul v.val residueOne).trans
        ((congrArg (fun x => v.val • x) h).trans
          (((g.v 0 r (zero_add r)).hom.map_smul v.val residueOne).symm.trans
            (congrArg (fun x => g.v 0 r (zero_add r) x) hv).symm)))
  · have hv : v=0 := Subtype.ext (v.property hp)
    rw [hv,map_zero,map_zero]

end
end MaoLuDoubleCentralizer

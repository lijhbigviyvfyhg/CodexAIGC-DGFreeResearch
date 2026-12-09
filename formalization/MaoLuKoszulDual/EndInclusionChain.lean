import MaoLuKoszulDual.ClosedEnd
import MaoLuKoszulDual.GradedProductHom

namespace MaoLuKoszulDual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuExt MaoLuDG MaoLuResolution Limits
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

def endInclusionComponent (S : FiniteSemiFree D n) (q : ℤ) :
    zeroPiece (R:=R) (zeroEnd S) q →ₗ[R] aLinearCochains (vectorModule S) (vectorModule S) q :=
  if h : q=0 then h.symm ▸ ((endInclusionLinear S).comp (zeroPiece (R:=R) (zeroEnd S) 0).subtype) else 0

@[simp] theorem endInclusionComponent_zero (S : FiniteSemiFree D n) (x : zeroPiece (R:=R) (zeroEnd S) 0) :
    endInclusionComponent S 0 x=endInclusionLinear S x.val := rfl

theorem endInclusionComponent_nonzero (S : FiniteSemiFree D n) (q : ℤ) (hq : q≠0) :
    endInclusionComponent S q=0 := by simp only [endInclusionComponent,dif_neg hq]

def endInclusionChain (S : FiniteSemiFree D n) :
    constantComplex (R:=R) (zeroEnd S) ⟶ (endDG (vectorModule S)).X where
  f q := ModuleCat.ofHom (endInclusionComponent S q)
  comm' p q hpq := by
    change p+1=q at hpq
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    by_cases hp : p=0
    · subst p
      have hq : q=1 := by omega
      subst q
      change moduleHomDifferential (vectorModule S) (vectorModule S) 0 1
        (endInclusionLinear S x.val)=0
      exact endInclusionLinear_closed S x.val
    · have hx : x=0 := zeroPiece_eq_zero (zeroEnd S) p hp x
      rw [hx]
      simp only [map_zero]

end
end MaoLuKoszulDual

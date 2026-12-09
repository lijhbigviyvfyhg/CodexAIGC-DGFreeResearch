import MaoLuKoszulDual.EndInclusionChain

namespace MaoLuKoszulDual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuExt MaoLuDG MaoLuResolution Limits
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

theorem endInclusion_unit (S : FiniteSemiFree D n) :
    constantUnit (R:=R) (zeroEnd S) ≫ endInclusionChain S=endUnit (vectorModule S) := by
  apply from_single_hom_ext
  apply (cancel_epi (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv).1
  rw [HomologicalComplex.comp_f,← Category.assoc,constantUnit_component,endUnit_component]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change endInclusionLinear S (algebraMap R (zeroEnd S) r)=r • endIdentity (vectorModule S)
  rw [Algebra.algebraMap_eq_smul_one,map_smul,endInclusionLinear_one]

theorem endInclusion_mul (S : FiniteSemiFree D n) (i j q : ℤ) (h : i+j=q) :
    constantMul (R:=R) (zeroEnd S) i j q h ≫ (endInclusionChain S).f q=
      ((endInclusionChain S).f i ⊗ₘ (endInclusionChain S).f j) ≫ endComp (vectorModule S) i j q h := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change endInclusionComponent S q (constantMul (zeroEnd S) i j q h (x ⊗ₜ[R] y))=
    moduleCochainComp (endInclusionComponent S j y) (endInclusionComponent S i x) (by omega)
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j
      have hq : q=0 := by omega
      subst q
      exact (endInclusionLinear_mul S x.val y.val).symm
    · have hy : y=0 := zeroPiece_eq_zero (zeroEnd S) j hj y
      rw [hy]
      simp only [TensorProduct.tmul_zero,map_zero]
      apply Subtype.ext
      simp only [moduleCochainComp,ZeroMemClass.coe_zero,Cochain.zero_comp]
  · have hx : x=0 := zeroPiece_eq_zero (zeroEnd S) i hi x
    rw [hx]
    simp only [TensorProduct.zero_tmul,map_zero]
    apply Subtype.ext
    simp only [moduleCochainComp,ZeroMemClass.coe_zero,Cochain.comp_zero]

def endInclusionProductHom (S : FiniteSemiFree D n) :
    GradedProductHom (constantProduct (R:=R) (zeroEnd S)) (endProduct (vectorModule S)) where
  hom := endInclusionChain S
  unit := endInclusion_unit S
  component := endInclusion_mul S

/-- Actual DG algebra map from the ordinary closed endomorphism algebra in degree zero. -/
def endInclusion (S : FiniteSemiFree D n) :
    constantAlgebra (R:=R) (zeroEnd S) ⟶ endDG (vectorModule S) :=
  (endInclusionProductHom S).toAlgebraHom

end
end MaoLuKoszulDual

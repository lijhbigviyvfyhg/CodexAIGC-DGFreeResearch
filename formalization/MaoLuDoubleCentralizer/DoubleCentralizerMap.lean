import MaoLuDoubleCentralizer.LeftOperatorProduct

namespace MaoLuDoubleCentralizer
open Module CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuConstantModules MaoLuKoszulBimodules MaoLuBimod
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def resolutionLeftOperatorLinear (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) (q : ℤ) :
    zAlgPiece k q→ₗ[k]aLinearCochains (resolutionExtModule S φ) (resolutionExtModule S φ) q where
  toFun := resolutionLeftOperator S φ q
  map_add' := resolutionLeftOperator_add S φ q
  map_smul' := resolutionLeftOperator_smul S φ q

def doubleCentralizerChain (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    (dgAlgebra D).X⟶(endDG (resolutionExtModule S φ)).X where
  f q := ModuleCat.ofHom (resolutionLeftOperatorLinear S φ q)
  comm' p q hpq := by
    change p+1=q at hpq
    subst q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact resolutionLeftOperator_d S φ p a

theorem doubleCentralizerChain_unit (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    (algebraProduct D).unit≫doubleCentralizerChain S φ=endUnit (resolutionExtModule S φ) := by
  apply from_single_hom_ext
  apply (cancel_epi (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat k))).inv).1
  rw [HomologicalComplex.comp_f,←Category.assoc]
  erw [algebraUnit_component D,endUnit_component]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change resolutionLeftOperator S φ 0 (algebraUnit0 r)=r • endIdentity (resolutionExtModule S φ)
  have hc : algebraUnit0 r=r • algebraUnit0 1 := by
    simpa only [smul_eq_mul,mul_one] using (algebraUnit0 (R := k)).hom.map_smul r (1 : k)
  have hu := resolutionLeftOperator_unit S φ
  rw [dg_algebraUnitComponent] at hu
  exact (congrArg (resolutionLeftOperator S φ 0) hc).trans
    ((resolutionLeftOperator_smul S φ 0 r (algebraUnit0 1)).trans
      (congrArg (fun x => r • x) hu))

theorem doubleCentralizerChain_mul (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i j q : ℤ) (h : i+j=q) :
    (algebraProduct D).component i j q h≫(doubleCentralizerChain S φ).f q=
      ((doubleCentralizerChain S φ).f i⊗ₘ(doubleCentralizerChain S φ).f j)≫
        endComp (resolutionExtModule S φ) i j q h := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change resolutionLeftOperator S φ q (algebraMul i j q h (a⊗ₜ[k]b))=
    moduleCochainComp (resolutionLeftOperator S φ j b) (resolutionLeftOperator S φ i a) (by omega)
  have hm : mulElem (dgAlgebra D) i j q h a b=algebraMul i j q h (a⊗ₜ[k]b) := by
    change actionComponent (regularModule (dgAlgebra D)) i j q h (a⊗ₜ[k]b)=_
    rw [algebra_actionComponent]
    rfl
  exact (congrArg (resolutionLeftOperator S φ q) hm).symm.trans
    (resolutionLeftOperator_mul S φ i j q h a b).symm

def doubleCentralizerProductHom (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    GradedProductHom (algebraProduct D) (endProduct (resolutionExtModule S φ)) where
  hom := doubleCentralizerChain S φ
  unit := doubleCentralizerChain_unit S φ
  component := doubleCentralizerChain_mul S φ

/-- The actual original-DG-algebra left action on the Ext-linear endomorphism DG algebra. -/
def doubleCentralizerMap (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    dgAlgebra D⟶endDG (resolutionExtModule S φ) :=
  (doubleCentralizerProductHom S φ).toAlgebraHom

end
end MaoLuDoubleCentralizer

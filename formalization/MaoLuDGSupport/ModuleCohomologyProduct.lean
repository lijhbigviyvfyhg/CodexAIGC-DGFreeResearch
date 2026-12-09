import MaoLuDGSupport.ShortComplexProduct
import MaoLuDGSupport.ModuleInjectiveProduct
import DGAlgebra.ModuleHomological
import Mathlib.Algebra.Category.ModuleCat.AB

universe u v w
open CategoryTheory HomologicalComplex Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {S : Type u}

instance complexShortFunctor_preservesProduct (K : S → Complex.{u,u} R) (n : ℤ) :
    PreservesLimit (Discrete.functor K) (shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) n) := by
  refine preservesLimit_of_preserves_limit_cone (limit.isLimit (Discrete.functor K)) ?_
  refine ShortComplex.isLimitOfIsLimitπ _ ?_ ?_ ?_
  · exact isLimitOfPreserves
      (eval (ModuleCat R) (ComplexShape.up ℤ) ((ComplexShape.up ℤ).prev n))
      (limit.isLimit (Discrete.functor K))
  · exact isLimitOfPreserves (eval (ModuleCat R) (ComplexShape.up ℤ) n)
      (limit.isLimit (Discrete.functor K))
  · exact isLimitOfPreserves
      (eval (ModuleCat R) (ComplexShape.up ℤ) ((ComplexShape.up ℤ).next n))
      (limit.isLimit (Discrete.functor K))

instance complexCohomology_preservesProduct (K : S → Complex.{u,u} R) (n : ℤ) :
    PreservesLimit (Discrete.functor K) (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n) := by
  change PreservesLimit (Discrete.functor K)
    (shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) n ⋙ ShortComplex.homologyFunctor (ModuleCat R))
  infer_instance

instance complexCohomology_preservesProductsOfShape (n : ℤ) :
    PreservesLimitsOfShape (Discrete S) (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n) :=
  preservesLimitsOfShape_of_discrete _

def complexProductCohomologyIso (K : S → Complex.{u,u} R) (n : ℤ) :
    (∏ᶜ K).homology n ≅ ∏ᶜ fun s => (K s).homology n :=
  PreservesProduct.iso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n) K

@[reassoc]
theorem complexProductCohomology_π (K : S → Complex.{u,u} R) (n : ℤ) (s : S) :
    (complexProductCohomologyIso K n).hom ≫ Pi.π (fun s => (K s).homology n) s =
      homologyMap (Pi.π K s) n :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitOfHasProductOfPreservesLimit (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n) K)
    (productIsProduct (fun s => (K s).homology n)) ⟨s⟩

variable (A : Algebra R)

instance moduleCohomology_preservesProductsOfShape (n : ℤ) :
    PreservesLimitsOfShape (Discrete S) (moduleCohomology A n) := by
  change PreservesLimitsOfShape (Discrete S)
    (forgetModule A ⋙ homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n)
  infer_instance

instance homotopyCohomologyProjection_preservesProductsOfShape (n : ℤ) :
    PreservesLimitsOfShape (Discrete S) (toModuleHomotopy A ⋙ homotopyModuleCohomology A n) :=
  preservesLimitsOfShape_of_natIso (homotopyModuleCohomologyFactors A n).symm

def fanIsLimitOfULiftNat {D : Type v} [Category.{w} D] (P : ℕ → D) (X : D)
    (π : ∀ n, X ⟶ P n)
    (hc : IsLimit (Fan.mk X (fun n : ULift.{u} ℕ => π n.down))) :
    IsLimit (Fan.mk X π) := by
  refine mkFanLimit _ (fun t => hc.lift (Fan.mk t.pt (fun n : ULift.{u} ℕ => t.proj n.down))) ?_ ?_
  · intro t n
    exact Fan.IsLimit.lift_proj _ hc ⟨n⟩
  · intro t m hm
    apply Fan.IsLimit.hom_ext hc
    intro n
    rw [Fan.IsLimit.lift_proj _ hc n]
    exact hm n.down

def moduleSequenceCohomologyFanIsLimit (P : ℕ → LeftModule A) (q : ℤ) :
    IsLimit (Fan.mk ((homotopyModuleCohomology A q).obj ((toModuleHomotopy A).obj (moduleSequenceProduct P)))
      (fun n => (homotopyModuleCohomology A q).map ((toModuleHomotopy A).map (moduleSequenceπ P n)))) := by
  apply fanIsLimitOfULiftNat
  exact isLimitFanMkObjOfIsLimit (toModuleHomotopy A ⋙ homotopyModuleCohomology A q)
    (fun n : ULift.{u} ℕ => P n.down) (moduleProductπ _) (productIsProduct _)

end DGAlgebra

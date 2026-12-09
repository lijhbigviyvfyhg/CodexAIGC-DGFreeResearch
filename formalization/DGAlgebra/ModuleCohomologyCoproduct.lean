import DGAlgebra.ShortComplexCoproduct
import DGAlgebra.ModuleHomological
import DGAlgebra.ModuleProjectiveCoproduct
import Mathlib.Algebra.Category.ModuleCat.AB

/-! Cohomology of DG modules commutes with arbitrary coproducts. -/

universe u v w
open CategoryTheory HomologicalComplex Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {S : Type u}

instance complexShortFunctor_preservesCoproduct (K : S → Complex.{u,u} R) (n : ℤ) :
    PreservesColimit (Discrete.functor K) (shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) n) := by
  refine preservesColimit_of_preserves_colimit_cocone (colimit.isColimit (Discrete.functor K)) ?_
  refine ShortComplex.isColimitOfIsColimitπ _ ?_ ?_ ?_
  · exact isColimitOfPreserves
      (eval (ModuleCat R) (ComplexShape.up ℤ) ((ComplexShape.up ℤ).prev n))
      (colimit.isColimit (Discrete.functor K))
  · exact isColimitOfPreserves (eval (ModuleCat R) (ComplexShape.up ℤ) n)
      (colimit.isColimit (Discrete.functor K))
  · exact isColimitOfPreserves
      (eval (ModuleCat R) (ComplexShape.up ℤ) ((ComplexShape.up ℤ).next n))
      (colimit.isColimit (Discrete.functor K))

instance complexCohomology_preservesCoproduct (K : S → Complex.{u,u} R) (n : ℤ) :
    PreservesColimit (Discrete.functor K) (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n) := by
  change PreservesColimit (Discrete.functor K)
    (shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) n ⋙ ShortComplex.homologyFunctor (ModuleCat R))
  infer_instance

instance complexCohomology_preservesCoproductsOfShape (n : ℤ) :
    PreservesColimitsOfShape (Discrete S) (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n) :=
  preservesColimitsOfShape_of_discrete _

def complexCoproductCohomologyIso (K : S → Complex.{u,u} R) (n : ℤ) :
    (∐ K).homology n ≅ ∐ fun s => (K s).homology n :=
  PreservesCoproduct.iso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n) K

@[reassoc]
theorem complexCoproductCohomology_ι (K : S → Complex.{u,u} R) (n : ℤ) (s : S) :
    homologyMap (Sigma.ι K s) n ≫ (complexCoproductCohomologyIso K n).hom =
      Sigma.ι (fun s => (K s).homology n) s :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitOfHasCoproductOfPreservesColimit (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n) K)
    (coproductIsCoproduct (fun s => (K s).homology n)) ⟨s⟩

variable (A : Algebra R)

instance moduleCohomology_preservesCoproductsOfShape (n : ℤ) :
    PreservesColimitsOfShape (Discrete S) (moduleCohomology A n) := by
  change PreservesColimitsOfShape (Discrete S)
    (forgetModule A ⋙ homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n)
  infer_instance

instance homotopyCohomologyProjection_preservesCoproductsOfShape (n : ℤ) :
    PreservesColimitsOfShape (Discrete S) (toModuleHomotopy A ⋙ homotopyModuleCohomology A n) :=
  preservesColimitsOfShape_of_natIso (homotopyModuleCohomologyFactors A n).symm

def cofanIsColimitOfULiftNat {D : Type v} [Category.{w} D] (P : ℕ → D) (X : D)
    (ι : ∀ n, P n ⟶ X)
    (hc : IsColimit (Cofan.mk X (fun n : ULift.{u} ℕ => ι n.down))) :
    IsColimit (Cofan.mk X ι) := by
  refine mkCofanColimit _ (fun t => hc.desc (Cofan.mk t.pt (fun n : ULift.{u} ℕ => t.inj n.down))) ?_ ?_
  · intro t n
    exact Cofan.IsColimit.inj_desc _ hc ⟨n⟩
  · intro t m hm
    apply Cofan.IsColimit.hom_ext hc
    intro n
    rw [Cofan.IsColimit.inj_desc _ hc n]
    exact hm n.down

def moduleSequenceCohomologyCofanIsColimit (P : ℕ → LeftModule A) (q : ℤ) :
    IsColimit (Cofan.mk ((homotopyModuleCohomology A q).obj ((toModuleHomotopy A).obj (moduleSequenceSum P)))
      (fun n => (homotopyModuleCohomology A q).map ((toModuleHomotopy A).map (moduleSequenceι P n)))) := by
  apply cofanIsColimitOfULiftNat
  exact isColimitCofanMkObjOfIsColimit (toModuleHomotopy A ⋙ homotopyModuleCohomology A q)
    (fun n : ULift.{u} ℕ => P n.down) (moduleCoproductι _)
    (moduleCoproductIsColimit _)

end DGAlgebra

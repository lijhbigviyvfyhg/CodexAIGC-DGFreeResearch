import MaoLuKoszulEvaluation.Support.ModuleHomPrecompDGLaws
import MaoLuKoszulEvaluation.Support.BimoduleHomDGFunctor
import MaoLuBimoduleBidual.Support.BimoduleHomBifunctor
import MaoLuKoszulEvaluation.Support.ModuleDGBimoduleLiftFunctor

/-! Contravariant functoriality of the actual Hom DG functor in the bimodule parameter. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A : Algebra R}

def bimoduleHomDGNatTrans {P P' : Bimod B A} (f : P ⟶ P') :
    ModuleDGNatTrans (bimoduleHomDGFunctor P') (bimoduleHomDGFunctor P) where
  toNatTrans := bimoduleHomModuleNatTrans f
  naturality {M N n} g := by
    apply Subtype.ext
    change (moduleHomHomogeneousPostcomp (InternalBimodule.toLeftModule P') g).comp
        (Cochain.ofHom ((bimoduleHomModuleNatTrans f).app N).hom) (add_zero n) =
      (Cochain.ofHom ((bimoduleHomModuleNatTrans f).app M).hom).comp
        (moduleHomHomogeneousPostcomp (InternalBimodule.toLeftModule P) g) (zero_add n)
    rw [bimoduleHomModuleNatTrans_hom, bimoduleHomModuleNatTrans_hom]
    have h := moduleHomPrecompHomogeneous_postcomp
      (strictMapToModuleCocycle (bimoduleLeftMap f)).val g (add_zero n)
    simpa only [zero_mul, Int.negOnePow_zero, one_smul, moduleHomPrecompHomogeneous_ofHom] using h

def bimoduleHomDGFunctorFamily (B A : Algebra R) :
    (Bimod B A)ᵒᵖ ⥤ ModuleDGFunctorToModule B A where
  obj P := bimoduleHomDGFunctor P.unop
  map f := bimoduleHomDGNatTrans f.unop
  map_id P := by
    apply ModuleDGNatTrans.ext_app
    intro M
    change ((bimoduleHomModuleNatTrans (𝟙 P.unop)).app M) =
      (ModuleDGNatTrans.identity (bimoduleHomDGFunctor P.unop)).toNatTrans.app M
    rw [ModuleDGNatTrans.identity_app]
    exact congr_app ((bimoduleHomModuleBifunctor B A).map_id P) M
  map_comp {P P' P''} f g := by
    apply ModuleDGNatTrans.ext_app
    intro M
    change (bimoduleHomModuleNatTrans (g.unop ≫ f.unop)).app M =
      (ModuleDGNatTrans.comp (bimoduleHomDGNatTrans f.unop)
        (bimoduleHomDGNatTrans g.unop)).toNatTrans.app M
    rw [ModuleDGNatTrans.comp_app]
    exact congr_app ((bimoduleHomModuleBifunctor B A).map_comp f g) M

def envelopingHomStrictFamily (B A C : Algebra R) :
    (LeftModule (envelopingAlgebra B A))ᵒᵖ ⥤
      HomotopyDerived (envelopingAlgebra B C) ⥤ HomotopyDerived (envelopingAlgebra A C) :=
  (bimoduleEnvelopingEquivalence B A).inverse.op ⋙ bimoduleHomDGFunctorFamily B A ⋙
    moduleDGBimoduleLiftFunctor B A C ⋙
      moduleDGRightDerivedFunctor (envelopingAlgebra B C) (envelopingAlgebra A C)

end DGAlgebra

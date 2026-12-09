import MaoLuDGSupport.ModuleDerivedProducts

universe u
open CategoryTheory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R) {S : Type u}

instance strictToHomotopyDerived_preservesCoproductsOfShape :
    PreservesColimitsOfShape (Discrete S) (strictToHomotopyDerived A) :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete S) (toModuleHomotopy A ⋙ homotopyToDerived A))

instance strictToHomotopyDerived_preservesProductsOfShape :
    PreservesLimitsOfShape (Discrete S) (strictToHomotopyDerived A) :=
  inferInstanceAs (PreservesLimitsOfShape (Discrete S) (toModuleHomotopy A ⋙ homotopyToDerived A))

def strictDerivedModuleCoproductIsColimit (M : S → LeftModule A) :
    IsColimit (Cofan.mk ((strictToHomotopyDerived A).obj (moduleCoproduct M))
      (fun s => (strictToHomotopyDerived A).map (moduleCoproductι M s))) :=
  isColimitCofanMkObjOfIsColimit (strictToHomotopyDerived A) M (moduleCoproductι M)
    (moduleCoproductIsColimit M)

def strictDerivedModuleCoproductIso (M : S → LeftModule A) :
    (strictToHomotopyDerived A).obj (moduleCoproduct M) ≅
      ∐ fun s => (strictToHomotopyDerived A).obj (M s) :=
  (strictDerivedModuleCoproductIsColimit A M).coconePointUniqueUpToIso (coproductIsCoproduct _)

@[reassoc]
theorem strictDerivedModuleCoproductIso_ι (M : S → LeftModule A) (s : S) :
    (strictToHomotopyDerived A).map (moduleCoproductι M s) ≫ (strictDerivedModuleCoproductIso A M).hom =
      Sigma.ι (fun s => (strictToHomotopyDerived A).obj (M s)) s :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (strictDerivedModuleCoproductIsColimit A M) (coproductIsCoproduct _) ⟨s⟩

def strictDerivedModuleProductIsLimit (M : S → LeftModule A) :
    IsLimit (Fan.mk ((strictToHomotopyDerived A).obj (moduleProduct M))
      (fun s => (strictToHomotopyDerived A).map (moduleProductπ M s))) :=
  isLimitOfHasProductOfPreservesLimit (strictToHomotopyDerived A) M

instance toDerived_preservesCoproductsOfShape :
    PreservesColimitsOfShape (Discrete S) (toDerived A) :=
  preservesColimitsOfShape_of_natIso (derivedEquivalenceInverseFactors A)

instance toDerived_preservesProductsOfShape :
    PreservesLimitsOfShape (Discrete S) (toDerived A) :=
  preservesLimitsOfShape_of_natIso (derivedEquivalenceInverseFactors A)

end DGAlgebra

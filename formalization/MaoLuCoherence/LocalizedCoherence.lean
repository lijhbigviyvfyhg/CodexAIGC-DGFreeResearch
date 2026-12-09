import MaoLuCoherence.FlatStrictCoherence

namespace MaoLuCoherence
open CategoryTheory DGAlgebra
open MaoLuDerivedPairs
noncomputable section
universe u
variable {k : Type u} [Field k]

attribute [local instance] flatQuasiIsomorphisms_multiplicative toFlatDerived_localization

local instance pairContainsIdentities (A B : DGAlgebra.Algebra k) :
    (flatQuasiIsomorphisms (A,B)).ContainsIdentities where
  id_mem M := inferInstanceAs (QuasiIso (𝟙 M.obj.X))

local instance pairIsLocalization (A B : DGAlgebra.Algebra k) :
    (toFlatDerived (A,B)).IsLocalization (flatQuasiIsomorphisms (A,B)) :=
  toFlatDerived_localization (A,B)

def explicitAssociatorNatIso (A B C D : DGAlgebra.Algebra k) :
    bifunctorComp₁₂ (explicitCurriedTensor A B C) (explicitCurriedTensor A C D) ≅
      bifunctorComp₂₃ (explicitCurriedTensor A B D) (explicitCurriedTensor B C D) :=
  Localization.associator
    (toFlatDerived (A,B)) (toFlatDerived (B,C)) (toFlatDerived (C,D))
    (toFlatDerived (A,C)) (toFlatDerived (B,D)) (toFlatDerived (A,D))
    (flatQuasiIsomorphisms (A,B)) (flatQuasiIsomorphisms (B,C))
    (flatQuasiIsomorphisms (C,D)) (flatQuasiIsomorphisms (A,C))
    (flatQuasiIsomorphisms (B,D))
    (flatAssociatorNatIso A B C D)
    (explicitCurriedTensor A B C) (explicitCurriedTensor A C D)
    (explicitCurriedTensor A B D) (explicitCurriedTensor B C D)

theorem explicitAssociator_hom_app (A B C D : DGAlgebra.Algebra k)
    (M : FlatBimodule (A,B)) (N : FlatBimodule (B,C)) (P : FlatBimodule (C,D)) :
    ((((explicitAssociatorNatIso A B C D).hom.app ((toFlatDerived (A,B)).obj M)).app
      ((toFlatDerived (B,C)).obj N)).app ((toFlatDerived (C,D)).obj P))=
      (toFlatDerived (A,D)).map (flatAssociator M N P).hom := by
  rw [explicitAssociatorNatIso,Localization.associator_hom_app_app_app]
  simp only [Localization.Lifting₂.iso,explicitCurriedTensor_lifting,
    explicitCurriedTensorFactors,curriedLocalizationFactors,
    NatIso.ofComponents_hom_app,NatIso.ofComponents_inv_app,
    Iso.refl_hom,Iso.refl_inv]
  rfl

def explicitLeftUnitorComponent (A B : DGAlgebra.Algebra k) (M : FlatDerivedBimodule (A,B)) :
    ((explicitCurriedTensor A A B).obj ((toFlatDerived (A,A)).obj (flatUnit A))).obj M ≅ M := by
  rcases M with ⟨⟨M⟩⟩
  exact (toFlatDerived (A,B)).mapIso (flatLeftUnitor M)

def explicitLeftUnitorNatIso (A B : DGAlgebra.Algebra k) :
    (explicitCurriedTensor A A B).obj ((toFlatDerived (A,A)).obj (flatUnit A)) ≅
      𝟭 (FlatDerivedBimodule (A,B)) :=
  localizationIsoOfGenerators (flatQuasiIsomorphisms (A,B)) _ _
    (explicitLeftUnitorComponent A B) (by
      intro M N f
      change ((explicitCurriedTensor A A B).obj ((toFlatDerived (A,A)).obj (flatUnit A))).map
        ((toFlatDerived (A,B)).map f) ≫ (toFlatDerived (A,B)).map (flatLeftUnitor N).hom=
        (toFlatDerived (A,B)).map (flatLeftUnitor M).hom ≫ (toFlatDerived (A,B)).map f
      rw [explicitCurriedTensor_obj_map,←CategoryTheory.Functor.map_comp,
        ←CategoryTheory.Functor.map_comp]
      exact (toFlatDerived (A,B)).congr_map ((flatLeftUnitorNatIso A B).hom.naturality f))

theorem explicitLeftUnitor_hom_app (A B : DGAlgebra.Algebra k) (M : FlatBimodule (A,B)) :
    (explicitLeftUnitorNatIso A B).hom.app ((toFlatDerived (A,B)).obj M)=
      (toFlatDerived (A,B)).map (flatLeftUnitor M).hom := rfl

theorem explicitLeftUnitor_hom_as (A B : DGAlgebra.Algebra k) (M : FlatDerivedBimodule (A,B)) :
    (explicitLeftUnitorNatIso A B).hom.app M=
      (toFlatDerived (A,B)).map (flatLeftUnitor M.as.obj).hom := by
  rcases M with ⟨⟨M⟩⟩
  rfl

def explicitRightUnitorComponent (A B : DGAlgebra.Algebra k) (M : FlatDerivedBimodule (A,B)) :
    ((explicitCurriedTensor A B B).obj M).obj ((toFlatDerived (B,B)).obj (flatUnit B)) ≅ M := by
  rcases M with ⟨⟨M⟩⟩
  exact (toFlatDerived (A,B)).mapIso (flatRightUnitor M)

def explicitRightUnitorNatIso (A B : DGAlgebra.Algebra k) :
    (explicitCurriedTensor A B B).flip.obj ((toFlatDerived (B,B)).obj (flatUnit B)) ≅
      𝟭 (FlatDerivedBimodule (A,B)) :=
  localizationIsoOfGenerators (flatQuasiIsomorphisms (A,B)) _ _
    (explicitRightUnitorComponent A B) (by
      intro M N f
      change ((explicitCurriedTensor A B B).map ((toFlatDerived (A,B)).map f)).app
        ((toFlatDerived (B,B)).obj (flatUnit B)) ≫
        (toFlatDerived (A,B)).map (flatRightUnitor N).hom=
        (toFlatDerived (A,B)).map (flatRightUnitor M).hom ≫ (toFlatDerived (A,B)).map f
      rw [explicitCurriedTensor_map_app,←CategoryTheory.Functor.map_comp,
        ←CategoryTheory.Functor.map_comp]
      exact (toFlatDerived (A,B)).congr_map ((flatRightUnitorNatIso A B).hom.naturality f))

theorem explicitRightUnitor_hom_app (A B : DGAlgebra.Algebra k) (M : FlatBimodule (A,B)) :
    (explicitRightUnitorNatIso A B).hom.app ((toFlatDerived (A,B)).obj M)=
      (toFlatDerived (A,B)).map (flatRightUnitor M).hom := rfl

theorem explicitRightUnitor_hom_as (A B : DGAlgebra.Algebra k) (M : FlatDerivedBimodule (A,B)) :
    (explicitRightUnitorNatIso A B).hom.app M=
      (toFlatDerived (A,B)).map (flatRightUnitor M.as.obj).hom := by
  rcases M with ⟨⟨M⟩⟩
  rfl

end
end MaoLuCoherence

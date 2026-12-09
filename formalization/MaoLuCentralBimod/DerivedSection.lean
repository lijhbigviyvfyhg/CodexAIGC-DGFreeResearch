import MaoLuCentralBimod.CentralFunctor

namespace MaoLuCentralBimod
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem central_inverts : (quasiIsomorphisms (constantAlgebra (R := R) S)).IsInvertedBy
    (centralFunctor ⋙ toDerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)) := by
  intro M N f hf
  exact (toDerivedBimodule_map_isIso_iff _ _ _).2 hf

def centralDerived : DGAlgebra.Derived (constantAlgebra (R := R) S) ⥤
    DerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) :=
  Localization.lift (centralFunctor ⋙ toDerivedBimodule _ _) central_inverts (toDerived _)

def centralDerivedFactors : toDerived (constantAlgebra (R := R) S) ⋙ centralDerived ≅
    centralFunctor ⋙ toDerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) :=
  Localization.fac _ central_inverts (toDerived _)

def centralSectionBefore : toDerived (constantAlgebra (R := R) S) ⋙
    (centralDerived ⋙ derivedForgetRightAction (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)) ≅
      toDerived (constantAlgebra (R := R) S) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight centralDerivedFactors _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft centralFunctor (derivedForgetRightActionFactors _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight centralLeftNatIso _ ≪≫
    Functor.leftUnitor _

def centralDerivedSection : centralDerived (R := R) (S := S) ⋙
    derivedForgetRightAction (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) ≅
      𝟭 (DGAlgebra.Derived (constantAlgebra (R := R) S)) :=
  Localization.liftNatIso (toDerived _) (quasiIsomorphisms _) _ _ _ _ centralSectionBefore

instance centralDerived_faithful : (centralDerived (R := R) (S := S)).Faithful where
  map_injective {X Y} f g h := by
    let G := derivedForgetRightAction (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)
    let η := centralDerivedSection (R := R) (S := S)
    have he := congrArg (fun z => G.map z) h
    apply (cancel_epi (η.hom.app X)).1
    calc
      η.hom.app X ≫ f = G.map (centralDerived.map f) ≫ η.hom.app Y := (η.hom.naturality f).symm
      _ = G.map (centralDerived.map g) ≫ η.hom.app Y := congrArg (fun z => z ≫ η.hom.app Y) he
      _ = η.hom.app X ≫ g := η.hom.naturality g

def isoOfCentralDerivedIso {X Y : DGAlgebra.Derived (constantAlgebra (R := R) S)}
    (e : (centralDerived (R := R) (S := S)).obj X ≅ centralDerived.obj Y) : X ≅ Y :=
  (centralDerivedSection.app X).symm ≪≫ (derivedForgetRightAction _ _).mapIso e ≪≫
    centralDerivedSection.app Y

end
end MaoLuCentralBimod

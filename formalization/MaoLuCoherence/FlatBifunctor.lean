import MaoLuCoherence.LocalizeBifunctor

namespace MaoLuCoherence
open CategoryTheory DGAlgebra
open MaoLuDerivedPairs
noncomputable section
universe u
variable {k : Type u} [Field k] (A B C : DGAlgebra.Algebra k)

abbrev flatCurried := Functor.curry.obj (flatTensor A B C)

theorem flatCurried_right_inverts (M : FlatBimodule (A,B)) :
    (flatQuasiIsomorphisms (B,C)).IsInvertedBy
      ((targetCurried (flatQuasiIsomorphisms (A,C)) (flatCurried A B C)).obj M) := by
  intro N N' g hg
  exact @flatTensor_inverts k _ A B C (M,N) (M,N') (𝟙 M,g)
    ⟨inferInstanceAs (QuasiIso (𝟙 M.obj.X)),hg⟩

theorem flatCurried_left_inverts {M M' : FlatBimodule (A,B)} (f : M ⟶ M')
    (hf : flatQuasiIsomorphisms (A,B) f) (N : FlatBimodule (B,C)) :
    IsIso (((targetCurried (flatQuasiIsomorphisms (A,C)) (flatCurried A B C)).map f).app N) := by
  exact @flatTensor_inverts k _ A B C (M,N) (M',N) (f,𝟙 N)
    ⟨hf,inferInstanceAs (QuasiIso (𝟙 N.obj.X))⟩

def explicitCurriedTensor : FlatDerivedBimodule (A,B) ⥤
    FlatDerivedBimodule (B,C) ⥤ FlatDerivedBimodule (A,C) :=
  curriedLocalization (flatQuasiIsomorphisms (A,B)) (flatQuasiIsomorphisms (B,C))
    (flatQuasiIsomorphisms (A,C)) (flatCurried A B C)
    (flatCurried_right_inverts A B C) (flatCurried_left_inverts A B C)

def explicitFlatTensor : FlatDerivedBimodule (A,B) × FlatDerivedBimodule (B,C) ⥤
    FlatDerivedBimodule (A,C) := Functor.uncurry.obj (explicitCurriedTensor A B C)

theorem explicitFlatTensor_obj (M : FlatBimodule (A,B)) (N : FlatBimodule (B,C)) :
    (explicitFlatTensor A B C).obj ((toFlatDerived (A,B)).obj M,(toFlatDerived (B,C)).obj N)=
      (toFlatDerived (A,C)).obj ((flatTensor A B C).obj (M,N)) := rfl

theorem explicitCurriedTensor_map_app {M M' : FlatBimodule (A,B)} (f : M ⟶ M')
    (N : FlatBimodule (B,C)) :
    ((explicitCurriedTensor A B C).map ((toFlatDerived (A,B)).map f)).app
      ((toFlatDerived (B,C)).obj N)=
      (toFlatDerived (A,C)).map ((flatTensor A B C).map (f,𝟙 N)) :=
  curriedLocalization_map_app _ _ _ _ _ _ f N

theorem explicitCurriedTensor_obj_map (M : FlatBimodule (A,B))
    {N N' : FlatBimodule (B,C)} (g : N ⟶ N') :
    ((explicitCurriedTensor A B C).obj ((toFlatDerived (A,B)).obj M)).map
      ((toFlatDerived (B,C)).map g)=
      (toFlatDerived (A,C)).map ((flatTensor A B C).map (𝟙 M,g)) :=
  curriedLocalization_obj_map _ _ _ _ _ _ M g

theorem explicitCurriedTensor_map_app_as {M M' : FlatBimodule (A,B)} (f : M ⟶ M')
    (N : FlatDerivedBimodule (B,C)) :
    ((explicitCurriedTensor A B C).map ((toFlatDerived (A,B)).map f)).app N=
      (toFlatDerived (A,C)).map (((flatCurried A B C).map f).app N.as.obj) := by
  rcases N with ⟨⟨N⟩⟩
  exact explicitCurriedTensor_map_app A B C f N

theorem explicitCurriedTensor_obj_map_as (M : FlatDerivedBimodule (A,B))
    {N N' : FlatBimodule (B,C)} (g : N ⟶ N') :
    ((explicitCurriedTensor A B C).obj M).map ((toFlatDerived (B,C)).map g)=
      (toFlatDerived (A,C)).map (((flatCurried A B C).obj M.as.obj).map g) := by
  rcases M with ⟨⟨M⟩⟩
  exact explicitCurriedTensor_obj_map A B C M g

theorem explicitFlatTensor_map {M M' : FlatBimodule (A,B)} {N N' : FlatBimodule (B,C)}
    (f : M ⟶ M') (g : N ⟶ N') :
    (explicitFlatTensor A B C).map
      (X := ((toFlatDerived (A,B)).obj M,(toFlatDerived (B,C)).obj N))
      (Y := ((toFlatDerived (A,B)).obj M',(toFlatDerived (B,C)).obj N'))
      ((toFlatDerived (A,B)).map f,(toFlatDerived (B,C)).map g)=
      (toFlatDerived (A,C)).map ((flatTensor A B C).map (f,g)) := by
  change ((explicitCurriedTensor A B C).map ((toFlatDerived (A,B)).map f)).app
    ((toFlatDerived (B,C)).obj N) ≫
    ((explicitCurriedTensor A B C).obj ((toFlatDerived (A,B)).obj M')).map
      ((toFlatDerived (B,C)).map g)=_
  rw [explicitCurriedTensor_map_app,explicitCurriedTensor_obj_map,←CategoryTheory.Functor.map_comp,
    ←CategoryTheory.Functor.map_comp]
  rfl

def explicitCurriedTensorFactors :
    (((Functor.whiskeringLeft₂ (FlatDerivedBimodule (A,C))).obj (toFlatDerived (A,B))).obj
      (toFlatDerived (B,C))).obj (explicitCurriedTensor A B C) ≅
      flatCurried A B C ⋙
        (Functor.whiskeringRight _ _ _).obj (toFlatDerived (A,C)) :=
  curriedLocalizationFactors _ _ _ _ _ _

instance explicitCurriedTensor_lifting :
    Localization.Lifting₂ (toFlatDerived (A,B)) (toFlatDerived (B,C))
      (flatQuasiIsomorphisms (A,B)) (flatQuasiIsomorphisms (B,C))
      (flatCurried A B C ⋙ (Functor.whiskeringRight _ _ _).obj (toFlatDerived (A,C)))
      (explicitCurriedTensor A B C) where
  iso' := explicitCurriedTensorFactors A B C

end
end MaoLuCoherence

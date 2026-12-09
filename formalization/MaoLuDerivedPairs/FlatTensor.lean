import MaoLuDerivedPairs.DerivedFactors

namespace MaoLuDerivedPairs
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open MaoLuDerivedTensor
noncomputable section
universe u
variable {k : Type u} [Field k] (A B C : DGAlgebra.Algebra k)

theorem tensorMap_comp {A B C : DGAlgebra.Algebra k}
    {M M' M'' : Bimod A B} {N N' N'' : Bimod B C}
    (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    tensorMap (f ≫ f') (g ≫ g')=tensorMap f g ≫ tensorMap f' g' := by
  apply Bimod.hom_ext
  rw [Bimod.comp_hom',underlyingTensorMap,underlyingTensorMap,underlyingTensorMap]
  simp only [CategoryTheory.Functor.map_comp,relativeTensorMap_comp]

def flatTensor : FlatBimodule (A,B) × FlatBimodule (B,C) ⥤ FlatBimodule (A,C) where
  obj M := ⟨M.1.obj.tensorBimod M.2.obj,tensor_kFlat _ _ M.1.property M.2.property⟩
  map f := tensorMap f.1 f.2
  map_id M := by
    change tensorMap (𝟙 M.1.obj) (𝟙 M.2.obj)=𝟙 _
    simp only [tensorMap,Bimod.id_whiskerRight_bimod,Bimod.whiskerLeft_id_bimod,Category.id_comp]
  map_comp f g := tensorMap_comp f.1 g.1 f.2 g.2

def flatPairLocalization : FlatBimodule (A,B) × FlatBimodule (B,C) ⥤
    FlatDerivedBimodule (A,B) × FlatDerivedBimodule (B,C) :=
  (toFlatDerived (A,B)).prod (toFlatDerived (B,C))

instance flatPair_isLocalization :
    (flatPairLocalization A B C).IsLocalization
      ((flatQuasiIsomorphisms (A,B)).prod (flatQuasiIsomorphisms (B,C))) := by
  letI := MaoLuDerivedPairs.toFlatDerived_localization (A,B)
  letI := MaoLuDerivedPairs.toFlatDerived_localization (B,C)
  letI := MaoLuDerivedPairs.flatQuasiIsomorphisms_multiplicative (A,B)
  letI := MaoLuDerivedPairs.flatQuasiIsomorphisms_multiplicative (B,C)
  exact Functor.IsLocalization.prod (toFlatDerived (A,B)) (flatQuasiIsomorphisms (A,B))
    (toFlatDerived (B,C)) (flatQuasiIsomorphisms (B,C))

theorem flatTensor_inverts :
    ((flatQuasiIsomorphisms (A,B)).prod (flatQuasiIsomorphisms (B,C))).IsInvertedBy
      (flatTensor A B C ⋙ toFlatDerived (A,C)) := by
  letI := MaoLuDerivedPairs.toFlatDerived_localization (A,C)
  intro M N f hf
  have hq : flatQuasiIsomorphisms (A,C) ((flatTensor A B C).map f) :=
    tensorMap_quasiIso f.1 f.2 hf.1 hf.2 M.2.property N.2.property
  exact Localization.inverts (toFlatDerived (A,C)) (flatQuasiIsomorphisms (A,C)) _ hq

def derivedFlatTensor : FlatDerivedBimodule (A,B) × FlatDerivedBimodule (B,C) ⥤
    FlatDerivedBimodule (A,C) :=
  Localization.lift (flatTensor A B C ⋙ toFlatDerived (A,C)) (flatTensor_inverts A B C)
    (flatPairLocalization A B C)

def derivedFlatTensorFactors : flatPairLocalization A B C ⋙ derivedFlatTensor A B C ≅
    flatTensor A B C ⋙ toFlatDerived (A,C) :=
  Localization.fac (flatTensor A B C ⋙ toFlatDerived (A,C)) (flatTensor_inverts A B C)
    (flatPairLocalization A B C)

end
end MaoLuDerivedPairs

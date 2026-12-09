import MaoLuDerivedTensor.FlatTensorClosure
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Localization.Monoidal
import Mathlib.CategoryTheory.Monoidal.Skeleton

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
noncomputable section
universe u
variable {R : Type u} [CommRing R]

instance bimoduleMonoidal (A : DGAlgebra.Algebra R) : MonoidalCategory (Bimod A A) := by
  letI : Bicategory (DGAlgebra.Algebra R) := Bimod.monBicategory
  exact inferInstanceAs (MonoidalCategory (EndMonoidal A))

def flatBimodProperty (A : DGAlgebra.Algebra R) : ObjectProperty (Bimod A A) := IsBimoduleKFlat

instance flatBimodProperty_monoidal (A : DGAlgebra.Algebra R) : (flatBimodProperty A).IsMonoidal where
  prop_unit := regular_bimodule_kFlat A
  prop_tensor _ _ hP hQ := tensor_kFlat _ _ hP hQ

abbrev FlatBimodule (A : DGAlgebra.Algebra R) := (flatBimodProperty A).FullSubcategory

def flatQuasiIsomorphisms (A : DGAlgebra.Algebra R) : MorphismProperty (FlatBimodule A) :=
  (MaoLuBimod.bimoduleQuasiIsomorphisms A A).inverseImage (flatBimodProperty A).ι

instance flatQuasiIsomorphisms_multiplicative (A : DGAlgebra.Algebra R) :
    (flatQuasiIsomorphisms A).IsMultiplicative where
  id_mem M := inferInstanceAs (QuasiIso (𝟙 M.obj.X))
  comp_mem f g hf hg := by
    letI : QuasiIso f.hom := hf
    letI : QuasiIso g.hom := hg
    exact DGAlgebra.quasiIso_comp f.hom g.hom

instance flatQuasiIsomorphisms_monoidal (A : DGAlgebra.Algebra R) :
    (flatQuasiIsomorphisms A).IsMonoidal where
  whiskerLeft M {N N'} g hg := by
    have h := tensorMap_quasiIso (𝟙 M.obj) g (inferInstanceAs (QuasiIso (𝟙 M.obj.X))) hg
      N.property N'.property
    simpa only [tensorMap,Bimod.id_whiskerRight_bimod,Category.id_comp] using h
  whiskerRight {M M'} f hf N := by
    have h := tensorMap_quasiIso f (𝟙 N.obj) hf (inferInstanceAs (QuasiIso (𝟙 N.obj.X)))
      N.property N.property
    simpa only [tensorMap,Bimod.whiskerLeft_id_bimod,Category.comp_id] using h

abbrev FlatLocalization (A : DGAlgebra.Algebra R) := (flatQuasiIsomorphisms A).Localization

def FlatDerivedBimodule (A : DGAlgebra.Algebra R) :=
  LocalizedMonoidal (flatQuasiIsomorphisms A).Q (flatQuasiIsomorphisms A)
    (Iso.refl ((flatQuasiIsomorphisms A).Q.obj (𝟙_ (FlatBimodule A))))

instance flatDerivedCategory (A : DGAlgebra.Algebra R) : Category (FlatDerivedBimodule A) :=
  inferInstanceAs (Category (LocalizedMonoidal _ _ _))

instance flatDerivedMonoidal (A : DGAlgebra.Algebra R) : MonoidalCategory (FlatDerivedBimodule A) :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal _ _ _))

def toFlatDerived (A : DGAlgebra.Algebra R) : FlatBimodule A ⥤ FlatDerivedBimodule A :=
  Localization.Monoidal.toMonoidalCategory (flatQuasiIsomorphisms A).Q (flatQuasiIsomorphisms A)
    (Iso.refl ((flatQuasiIsomorphisms A).Q.obj (𝟙_ (FlatBimodule A))))

instance toFlatDerived_localization (A : DGAlgebra.Algebra R) :
    (toFlatDerived A).IsLocalization (flatQuasiIsomorphisms A) :=
  inferInstanceAs ((Localization.Monoidal.toMonoidalCategory _ _ _).IsLocalization _)

instance toFlatDerived_monoidal (A : DGAlgebra.Algebra R) : (toFlatDerived A).Monoidal :=
  inferInstanceAs ((Localization.Monoidal.toMonoidalCategory _ _ _).Monoidal)

end
end MaoLuDerivedTensor

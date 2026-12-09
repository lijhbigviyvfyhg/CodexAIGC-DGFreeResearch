import MaoLuEnvelope

namespace MaoLuDerivedPairs
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
open MaoLuDerivedTensor
noncomputable section
universe u
variable {k : Type u} [Field k]

def flatBimodProperty (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k) :
    ObjectProperty (Bimod p.1 p.2) := IsBimoduleKFlat

abbrev FlatBimodule (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k) := (flatBimodProperty p).FullSubcategory

def flatQuasiIsomorphisms (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k) :
    MorphismProperty (FlatBimodule p) :=
  (MaoLuBimod.bimoduleQuasiIsomorphisms p.1 p.2).inverseImage (flatBimodProperty p).ι

instance flatQuasiIsomorphisms_multiplicative (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k) :
    (flatQuasiIsomorphisms p).IsMultiplicative where
  id_mem M := inferInstanceAs (QuasiIso (𝟙 M.obj.X))
  comp_mem f g hf hg := by
    letI : QuasiIso f.hom := hf
    letI : QuasiIso g.hom := hg
    exact DGAlgebra.quasiIso_comp f.hom g.hom

def FlatDerivedBimodule (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k) :=
  (flatQuasiIsomorphisms p).Localization

instance flatDerivedCategory (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k) :
    Category (FlatDerivedBimodule p) :=
  inferInstanceAs (Category ((flatQuasiIsomorphisms p).Localization))

def toFlatDerived (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k) : FlatBimodule p ⥤ FlatDerivedBimodule p :=
  (flatQuasiIsomorphisms p).Q

instance toFlatDerived_localization (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k) :
    (toFlatDerived p).IsLocalization (flatQuasiIsomorphisms p) :=
  inferInstanceAs ((flatQuasiIsomorphisms p).Q.IsLocalization (flatQuasiIsomorphisms p))

end
end MaoLuDerivedPairs

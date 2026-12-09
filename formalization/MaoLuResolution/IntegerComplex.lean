import MaoLuResolution.QuasiIso
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

namespace MaoLuResolution
open CategoryTheory HomologicalComplex ComplexShape
noncomputable section

def integerComplex1 (R : Type) [CommRing R] : CochainComplex (ModuleCat R) ℤ :=
  (complex1 R).extend embeddingUpNat
def integerComplex2 (R : Type) [CommRing R] : CochainComplex (ModuleCat R) ℤ :=
  (complex2 R).extend embeddingUpNat
def integerTrivial (R : Type) [CommRing R] : CochainComplex (ModuleCat R) ℤ :=
  (trivialComplex R).extend embeddingUpNat

def integerAugmentation1 (R : Type) [CommRing R] : integerComplex1 R ⟶ integerTrivial R :=
  extendMap (augmentation1 R) embeddingUpNat
def integerAugmentation2 (R : Type) [CommRing R] : integerComplex2 R ⟶ integerTrivial R :=
  extendMap (augmentation2 R) embeddingUpNat

theorem integerAugmentation1_quasiIso (R : Type) [CommRing R] : QuasiIso (integerAugmentation1 R) :=
  (quasiIso_extendMap_iff (complex1 R) (trivialComplex R) (augmentation1 R) embeddingUpNat).mpr (augmentation1_quasiIso R)
theorem integerAugmentation2_quasiIso (R : Type) [CommRing R] : QuasiIso (integerAugmentation2 R) :=
  (quasiIso_extendMap_iff (complex2 R) (trivialComplex R) (augmentation2 R) embeddingUpNat).mpr (augmentation2_quasiIso R)

def integerHomologyIso1 (R : Type) [CommRing R] (q : ℤ) :
    (integerComplex1 R).homology q ≅ (integerTrivial R).homology q := by
  haveI := integerAugmentation1_quasiIso R
  exact isoOfQuasiIsoAt (integerAugmentation1 R) q
def integerHomologyIso2 (R : Type) [CommRing R] (q : ℤ) :
    (integerComplex2 R).homology q ≅ (integerTrivial R).homology q := by
  haveI := integerAugmentation2_quasiIso R
  exact isoOfQuasiIsoAt (integerAugmentation2 R) q

end
end MaoLuResolution

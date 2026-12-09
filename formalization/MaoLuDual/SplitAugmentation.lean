import MaoLuDual.FirstCell

namespace MaoLuDual
open CategoryTheory HomologicalComplex MaoLuBimod DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def firstCellChain3 {E : DGAlgebra.Algebra R} (c : OperatorMaurerPair E) : E.X ⟶ (finiteTwisted3 c).X where
  f p := (regularVectorInj E 3 0).hom.f p
  comm' p q h := by
    change p+1=q at h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact finiteTwisted3_d_first c p q h v

def firstCellChain4 {E : DGAlgebra.Algebra R} (c : OperatorMaurerTriple E) : E.X ⟶ (finiteTwisted4 c).X where
  f p := (regularVectorInj E 4 0).hom.f p
  comm' p q h := by
    change p+1=q at h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact finiteTwisted4_d_first c p q h v

theorem firstCellChain3_augmentation {A : DGAlgebra.Algebra R} (c : MaurerPair A) :
    firstCellChain3 (operatorMaurerPair (envelopingMaurerPair c)) ≫ (diagonalFiniteAugmentation3 c).hom=
      multiplication A := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (diagonalFiniteAugmentation3 c).hom.f p (Pi.single 0 v)=(multiplication A).f p v
  rw [diagonalFiniteAugmentation3_apply,Pi.single_eq_same]

theorem firstCellChain4_augmentation {A : DGAlgebra.Algebra R} (c : MaurerTriple A) :
    firstCellChain4 (operatorMaurerTriple (envelopingMaurerTriple c)) ≫ (diagonalFiniteAugmentation4 c).hom=
      multiplication A := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (diagonalFiniteAugmentation4 c).hom.f p (Pi.single 0 v)=(multiplication A).f p v
  rw [diagonalFiniteAugmentation4_apply,Pi.single_eq_same]

/-- An actual chain section of the diagonal augmentation, before any exactness claim. -/
def diagonalSection3 {A : DGAlgebra.Algebra R} (c : MaurerPair A) :
    A.X ⟶ (finiteTwisted3 (operatorMaurerPair (envelopingMaurerPair c))).X :=
  (envelopingRightMap A A).hom ≫ firstCellChain3 (operatorMaurerPair (envelopingMaurerPair c))

def diagonalSection4 {A : DGAlgebra.Algebra R} (c : MaurerTriple A) :
    A.X ⟶ (finiteTwisted4 (operatorMaurerTriple (envelopingMaurerTriple c))).X :=
  (envelopingRightMap A A).hom ≫ firstCellChain4 (operatorMaurerTriple (envelopingMaurerTriple c))

theorem diagonalSection3_augmentation {A : DGAlgebra.Algebra R} (c : MaurerPair A) :
    diagonalSection3 c ≫ (diagonalFiniteAugmentation3 c).hom=𝟙 A.X := by
  change ((envelopingRightMap A A).hom ≫ firstCellChain3 _) ≫ (diagonalFiniteAugmentation3 c).hom=_
  rw [Category.assoc,firstCellChain3_augmentation,diagonalRightMap_multiplication]

theorem diagonalSection4_augmentation {A : DGAlgebra.Algebra R} (c : MaurerTriple A) :
    diagonalSection4 c ≫ (diagonalFiniteAugmentation4 c).hom=𝟙 A.X := by
  change ((envelopingRightMap A A).hom ≫ firstCellChain4 _) ≫ (diagonalFiniteAugmentation4 c).hom=_
  rw [Category.assoc,firstCellChain4_augmentation,diagonalRightMap_multiplication]

theorem diagonalFiniteAugmentation3_homology_epi {A : DGAlgebra.Algebra R} (c : MaurerPair A) (q : ℤ) :
    Epi (homologyMap (diagonalFiniteAugmentation3 c).hom q) := by
  have he := congrArg (fun f : A.X ⟶ A.X => homologyMap f q) (diagonalSection3_augmentation c)
  simp only [homologyMap_comp,homologyMap_id] at he
  exact epi_of_epi_fac he

theorem diagonalFiniteAugmentation4_homology_epi {A : DGAlgebra.Algebra R} (c : MaurerTriple A) (q : ℤ) :
    Epi (homologyMap (diagonalFiniteAugmentation4 c).hom q) := by
  have he := congrArg (fun f : A.X ⟶ A.X => homologyMap f q) (diagonalSection4_augmentation c)
  simp only [homologyMap_comp,homologyMap_id] at he
  exact epi_of_epi_fac he

theorem diagonalAugmentation1_homology_epi (R : Type) [CommRing R] (q : ℤ) :
    Epi (homologyMap (diagonalAugmentation1 R).hom q) :=
  diagonalFiniteAugmentation3_homology_epi (paperMaurerPair1 R) q

theorem diagonalAugmentation2_homology_epi (R : Type) [CommRing R] (q : ℤ) :
    Epi (homologyMap (diagonalAugmentation2 R).hom q) :=
  diagonalFiniteAugmentation4_homology_epi (paperMaurerTriple2 R) q

end
end MaoLuDual

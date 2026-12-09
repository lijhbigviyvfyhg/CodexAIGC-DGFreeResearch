import MaoLuA1Diagonal.UniversalInclusion

namespace MaoLuA1Diagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuFreeDiagonal
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 300000

def universalAugmentation (E : DGAlgebra.Algebra R) (c : OperatorMaurerPair E)
    (b : aLinearCochains (regularModule E) (regularModule E) 1)
    (hb : δ 1 2 b.val+b.val.comp (n₁₂:=2) b.val (by omega)=0)
    {N : LeftModule E} (f : regularModule E ⟶ N)
    (hz : c.z.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0)
    (ha : c.a.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0)
    (hb0 : b.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0) :
    universalModule E c b hb ⟶ N :=
  twistMapOut _ _ (universalPerturbation_MC E c b hb) (regularVectorEval E 4 0 ≫ f) (by
    apply Cochain.ext
    intro p q h
    rw [Cochain.comp_v _ _ (add_zero 1) p q q h (by omega)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change f.hom.f q ((universalPerturbation E c b).val.v p q h v 0)=0
    rw [universalPerturbation_v]
    change f.hom.f q (c.z.val.v p q h (v 1)+c.a.val.v p q h (v 2)+b.val.v p q h (v 3))=0
    rw [map_add,map_add,cochain_postcomp_zero_apply c.z f hz p q h,
      cochain_postcomp_zero_apply c.a f ha p q h,cochain_postcomp_zero_apply b f hb0 p q h,
      add_zero,add_zero])

def a1PairOperators (R : Type) [CommRing R] := operatorMaurerPair (diagonalCoefficients1 R)
def a1BOperator (R : Type) [CommRing R] := regularRightOperator (E1 R) 1 (bDifference R)
def U1 (R : Type) [CommRing R] : LeftModule (E1 R) :=
  universalModule (E1 R) (a1PairOperators R) (a1BOperator R)
    (singleTwist_MC (E1 R) (bDifference R) (bDifference_square R))

def a1Inclusion (R : Type) [CommRing R] : (P1 R).X ⟶ (U1 R).X :=
  universalInclusion (E1 R) (a1PairOperators R) (a1BOperator R)
    (singleTwist_MC (E1 R) (bDifference R) (bDifference_square R))

def u1Augmentation (R : Type) [CommRing R] : U1 R ⟶ diagonal (A1 R) :=
  universalAugmentation (E1 R) (a1PairOperators R) (a1BOperator R)
    (singleTwist_MC (E1 R) (bDifference R) (bDifference_square R)) (diagonalGeneratorMap (A1 R))
    (regularRightOperator_postcomp_zero _ _ _ (diagonalGenerator_oddDifference (A1 R) _))
    (regularRightOperator_postcomp_zero _ _ _ (diagonalGenerator_oddDifference (A1 R) _))
    (regularRightOperator_postcomp_zero _ _ _ (diagonalGenerator_oddDifference (A1 R) _))

theorem u1Augmentation_apply (R : Type) [CommRing R] (q : ℤ) (v : (U1 R).X.X q) :
    (u1Augmentation R).hom.f q v=(multiplication (A1 R)).f q (v 0) := by
  change (diagonalGeneratorMap (A1 R)).hom.f q (v 0)=_
  rw [diagonalGeneratorMap_hom]
  rfl

def u1AugmentationChain (R : Type) [CommRing R] : (U1 R).X ⟶ (A1 R).X := (u1Augmentation R).hom

theorem a1Inclusion_augmentation (R : Type) [CommRing R] :
    a1Inclusion R ≫ u1AugmentationChain R=(diagonalAugmentation1 R).hom := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (u1Augmentation R).hom.f q (includeLinear (E1 R) q v)=(diagonalAugmentation1 R).hom.f q v
  rw [u1Augmentation_apply]
  exact (diagonalFiniteAugmentation3_apply (paperMaurerPair1 R) q v).symm

def u1Section (R : Type) [CommRing R] : (A1 R).X ⟶ (U1 R).X :=
  diagonalSection3 (paperMaurerPair1 R) ≫ a1Inclusion R

theorem u1Section_augmentation (R : Type) [CommRing R] :
    u1Section R ≫ u1AugmentationChain R=𝟙 (A1 R).X := by
  change (diagonalSection3 (paperMaurerPair1 R) ≫ a1Inclusion R) ≫ u1AugmentationChain R=_
  rw [Category.assoc,a1Inclusion_augmentation]
  exact diagonalSection3_augmentation (paperMaurerPair1 R)

end
end MaoLuA1Diagonal

import MaoLuA1Diagonal.TailBoundary

namespace MaoLuA1Diagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuFreeDiagonal
open CochainComplex.HomComplex
noncomputable section
variable (R : Type) [CommRing R]
set_option maxHeartbeats 300000

theorem a1Inclusion_d (p q : ℤ) (h : p+1=q) (v : (P1 R).X.X p) :
    (U1 R).X.d p q (includeLinear (E1 R) p v)=
      includeLinear (E1 R) q ((P1 R).X.d p q v) :=
  congrArg (fun f : (P1 R).X.X p ⟶ (U1 R).X.X q => f v) ((a1Inclusion R).comm p q)

def a1Retraction : (U1 R).X ⟶ (P1 R).X where
  f q := ModuleCat.ofHom ((truncateLinear (E1 R) q).comp ((tailProjection R).f q).hom)
  comm' p q h := by
    change p+1=q at h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply includeLinear_injective (E1 R) q
    change includeLinear (E1 R) q ((P1 R).X.d p q
      (truncateLinear (E1 R) p ((tailProjection R).f p v)))=
      includeLinear (E1 R) q (truncateLinear (E1 R) q ((tailProjection R).f q ((U1 R).X.d p q v)))
    rw [← a1Inclusion_d R p q h,
      include_truncate _ _ _ (tailProjection_last R p v),
      include_truncate _ _ _ (tailProjection_last R q ((U1 R).X.d p q v))]
    exact congrArg (fun f : (U1 R).X.X p ⟶ (U1 R).X.X q => f v) ((tailProjection R).comm p q)

theorem a1Retraction_inclusion : a1Retraction R ≫ a1Inclusion R=tailProjection R := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact include_truncate _ _ _ (tailProjection_last R q v)

theorem tailBoundary_include_zero (q : ℤ) (v : (P1 R).X.X q) :
    (tailBoundary R).f q (includeLinear (E1 R) q v)=0 := by
  rw [tailBoundary_f]
  change ![oddLinear (E1 R) (bDifference R) (q-1) q (by omega)
    (nativeTwistHomotopy q (q-1) rfl 0),0,0,0]=(0 : Fin 4 → (E1 R).X.X q)
  rw [map_zero,map_zero]
  funext t
  fin_cases t <;> rfl

theorem a1Inclusion_retraction : a1Inclusion R ≫ a1Retraction R=𝟙 (P1 R).X := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change truncateLinear (E1 R) q
    ((show (U1 R).X.X q from includeLinear (E1 R) q v)-
      (tailBoundary R).f q (includeLinear (E1 R) q v))=v
  rw [tailBoundary_include_zero,sub_zero,truncate_include]

def a1InclusionContraction : Homotopy (𝟙 (U1 R).X) (a1Retraction R ≫ a1Inclusion R) :=
  (Cochain.equivHomotopy _ _).symm ⟨tailHomotopyCochain R,by
    rw [a1Retraction_inclusion]
    change Cochain.ofHom (𝟙 (U1 R).X)=
      δ (-1) 0 (tailHomotopyCochain R)+Cochain.ofHom (𝟙 (U1 R).X-tailBoundary R)
    rw [Cochain.ofHom_sub,tailBoundary_ofHom]
    abel⟩

def a1InclusionHomotopyEquiv : HomotopyEquiv (P1 R).X (U1 R).X where
  hom := a1Inclusion R
  inv := a1Retraction R
  homotopyHomInvId := Homotopy.ofEq (a1Inclusion_retraction R)
  homotopyInvHomId := (a1InclusionContraction R).symm

theorem a1Inclusion_quasiIso : QuasiIso (a1Inclusion R) :=
  inferInstanceAs (QuasiIso (a1InclusionHomotopyEquiv R).hom)

theorem diagonalAugmentation1_quasiIso : IsQuasiIso (diagonalAugmentation1 R) := by
  haveI : QuasiIso (a1Inclusion R) := a1Inclusion_quasiIso R
  haveI : QuasiIso (u1AugmentationChain R) := u1Augmentation_quasiIso R
  have he : QuasiIso (a1Inclusion R ≫ u1AugmentationChain R) := inferInstance
  rw [a1Inclusion_augmentation] at he
  exact he

def a1DiagonalResolution : KProjectiveResolution (diagonal (A1 R)) :=
  MaoLuCY.pairDiagonalResolutionOfQuasiIso (A1 R) (paperMaurerPair1 R) (diagonalAugmentation1_quasiIso R)

def a1InverseDualIso : inverseDualRightDerived (A1 R) ≅ MaoLuCY.diagonalRightDerived (A1 R) :=
  MaoLuCY.inverseDualPairIsoOfQuasiIso (A1 R) (paperMaurerPair1 R) (diagonalAugmentation1_quasiIso R)

end
end MaoLuA1Diagonal

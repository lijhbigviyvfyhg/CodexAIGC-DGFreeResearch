import MaoLuKoszulDual.EndInclusionAlgebra
import MaoLuKoszulDual.AugmentationBasis

namespace MaoLuKoszulDual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuExt MaoLuDG MaoLuResolution Limits
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

def trivialHomZeroEquiv (S : FiniteSemiFree D n) :
    aLinearCochains (vectorModule S) (trivialModule D) 0 ≃ₗ[R] (Fin n → R) :=
  (homBasisEquiv S (trivialModule D) 0).trans (trivialTupleEquiv R n)

def endComparisonChain (S : FiniteSemiFree D n) (i : Fin n) (hmin : ∀ v,augF i (S.delta v)=0) :
    constantComplex (R:=R) (zeroEnd S) ⟶ moduleHomComplex (vectorModule S) (trivialModule D) :=
  endInclusionChain S ≫ moduleHomPostcomp (vectorModule S) (augmentationModule S i hmin)

theorem endComparisonChain_zero (S : FiniteSemiFree D n) (i : Fin n)
    (hmin : ∀ v,augF i (S.delta v)=0) (f : zeroPiece (R:=R) (zeroEnd S) 0) :
    trivialHomZeroEquiv S ((endComparisonChain S i hmin).f 0 f)=endAugmentation S i f.val := by
  funext j
  change (((endInclusionLinear S f.val).val.comp (Cochain.ofHom (augmentationModule S i hmin).hom)
    (add_zero 0)).v 0 0 (add_zero 0) (basisVector j)).val=augF i (f.val.val (Pi.single j 1))
  rw [Cochain.comp_zero_cochain_v,Cochain.ofHom_v,endInclusionLinear_cochain]
  change augF i (((zeroEndCochain S f.val).val.v 0 0 (add_zero 0) (basisVector j)).val)=_
  rw [zeroEndCochain_value]
  rfl

theorem endComparisonChain_zero_bijective (S : FiniteSemiFree D n) (i : Fin n)
    (hmin : ∀ v,augF i (S.delta v)=0) (hbij : Function.Bijective (endAugmentation S i)) :
    Function.Bijective ((endComparisonChain S i hmin).f 0) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply hbij.1
    have he := congrArg (trivialHomZeroEquiv S) h
    simpa only [endComparisonChain_zero] using he
  · intro y
    obtain ⟨x,hx⟩ := hbij.2 (trivialHomZeroEquiv S y)
    refine ⟨⟨x,by intro h; exact (h rfl).elim⟩,(trivialHomZeroEquiv S).injective ?_⟩
    exact (endComparisonChain_zero S i hmin _).trans hx

theorem endComparisonChain_isIso (S : FiniteSemiFree D n) (i : Fin n)
    (hmin : ∀ v,augF i (S.delta v)=0) (hbij : Function.Bijective (endAugmentation S i)) :
    IsIso (endComparisonChain S i hmin) := by
  letI (q : ℤ) : IsIso ((endComparisonChain S i hmin).f q) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    by_cases hq : q=0
    · subst q
      exact endComparisonChain_zero_bijective S i hmin hbij
    · constructor
      · intro x y _
        exact (zeroPiece_eq_zero (zeroEnd S) q hq x).trans (zeroPiece_eq_zero (zeroEnd S) q hq y).symm
      · intro y
        refine ⟨0,?_⟩
        rw [map_zero,trivialHom_eq_zero S hq y]
  exact HomologicalComplex.Hom.isIso_of_components _

theorem endInclusion_quasiIso_of_augmentation (S : FiniteSemiFree D n) (i : Fin n)
    (hmin : ∀ v,augF i (S.delta v)=0) (hbij : Function.Bijective (endAugmentation S i))
    (hqi : IsQuasiIso (augmentationModule S i hmin)) : QuasiIso (endInclusion S).hom := by
  let g := moduleHomPostcomp (vectorModule S) (augmentationModule S i hmin)
  haveI : QuasiIso g := moduleHomPostcomp_quasiIso (vectorModule S) (vectorModule_isKProjective S) _ hqi
  haveI : IsIso (endComparisonChain S i hmin) := endComparisonChain_isIso S i hmin hbij
  haveI : QuasiIso (endInclusionChain S ≫ g) := inferInstanceAs (QuasiIso (endComparisonChain S i hmin))
  exact _root_.quasiIso_of_comp_right (endInclusionChain S) g

theorem endInclusion1_quasiIso (R : Type) [CommRing R] [Nontrivial R] :
    QuasiIso (endInclusion (semiFree1 R)).hom :=
  endInclusion_quasiIso_of_augmentation _ 0 (augF_df1 0) (endAugmentation_bijective1 R) (dgAugmentation1_quasiIso R)

theorem endInclusion2_quasiIso (R : Type) [CommRing R] [Nontrivial R] :
    QuasiIso (endInclusion (semiFree2 R)).hom :=
  endInclusion_quasiIso_of_augmentation _ 0 (augF_df2 0) (endAugmentation_bijective2 R) (dgAugmentation2_quasiIso R)

end
end MaoLuKoszulDual

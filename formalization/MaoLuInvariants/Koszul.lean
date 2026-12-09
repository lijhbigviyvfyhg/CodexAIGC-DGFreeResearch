import MaoLuExt.DerivedRing

namespace MaoLuInvariants
open MaoLuDG MaoLuResolution MaoLuExt DGAlgebra
noncomputable section
variable {R : Type} [CommRing R]

/-- A finite minimal semi-free resolution of the actual trivial DG module.
The semi-free object has its actual `A`-basis in degree zero, and its
augmentation is a quasi-isomorphism in the DG module category.
Minimality means every coefficient of the differential lies in the
augmentation ideal. This is a sufficient witness for the usual DG Koszul
property; it does not assert Calabi--Yau duality or compactness. -/
structure FiniteKoszulResolution (D : DGData R) where
  rank : ℕ
  semiFree : FiniteSemiFree D rank
  minimal : ∀ (i : Fin rank) v, augF i (semiFree.delta v)=0
  base : Fin rank
  base_zero : base.val=0
  quasiIso : IsQuasiIso (augmentationModule semiFree base (minimal base))

def koszul1 (R : Type) [CommRing R] : FiniteKoszulResolution (data1 R) where
  rank := 3
  semiFree := semiFree1 R
  minimal := augF_df1
  base := 0
  base_zero := rfl
  quasiIso := dgAugmentation1_quasiIso R

def koszul2 (R : Type) [CommRing R] : FiniteKoszulResolution (data2 R) where
  rank := 4
  semiFree := semiFree2 R
  minimal := augF_df2
  base := 0
  base_zero := rfl
  quasiIso := dgAugmentation2_quasiIso R

theorem FiniteKoszulResolution.basis_zero {D : DGData R}
    (K : FiniteKoszulResolution D) (j : Fin K.rank) :
    VectorDegree 0 (Pi.single j (1 : A R)) := basis_degree j

theorem FiniteKoszulResolution.projective {D : DGData R}
    (K : FiniteKoszulResolution D) : IsKProjective (vectorModule K.semiFree) :=
  vectorModule_isKProjective K.semiFree

def FiniteKoszulResolution.derivedIso {D : DGData R} (K : FiniteKoszulResolution D) :=
  augmentationDerivedIso K.semiFree K.base (K.minimal K.base) K.quasiIso

end
end MaoLuInvariants

import MaoLuResidueParameters.ResidueAlgebras
namespace MaoLuResidueParameters
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLu41 MaoLuInvariants
open MaoLuTiltingAction MaoLuResidueOrbits MaoLuDerivedObstruction
noncomputable section
variable (k : Type) [Field k]

def originalDPicResidueEndAlgAut1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    End ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) ≃ₐ[k]
      End ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) :=
  shiftedEndAlgAut (R := k) (dpicModuleEquivalence (dgAlgebra (data1 k)) x)
    ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))
    (dpicResidueShiftIndex1 k x) (Classical.choice (dpicResidueShiftIndex1_spec k x))

theorem originalDPicResidueEndAlgAut1_eq_of_iso
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k)))
    (e : (dpicModuleEquivalence (dgAlgebra (data1 k)) x).functor.obj
      ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) ≅
      ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))⟦dpicResidueShiftIndex1 k x⟧) :
    originalDPicResidueEndAlgAut1 k x =
      shiftedEndAlgAut (R := k) (dpicModuleEquivalence (dgAlgebra (data1 k)) x)
        ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))
        (dpicResidueShiftIndex1 k x) e :=
  shiftedEndAlgAut_iso_independent _ _ (originalResidue1_commutativeEnd k) _ _ e

/-- An actual algebra automorphism of the complete residue Ext algebra,
constructed from the genuine original DPic module action and its proved shift. -/
def originalDPicExtAlgAut1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    Truncated k 3 ≃ₐ[k] Truncated k 3 :=
  (originalResidueEndAlgEquiv1 k).trans
    ((originalDPicResidueEndAlgAut1 k x).trans (originalResidueEndAlgEquiv1 k).symm)

def originalDPicMatrixParameter1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) : G1 k :=
  (truncatedAut1 k).symm (originalDPicExtAlgAut1 k x)

theorem originalDPicMatrixParameter1_spec (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    truncatedAut1 k (originalDPicMatrixParameter1 k x) = originalDPicExtAlgAut1 k x :=
  (truncatedAut1 k).apply_symm_apply _

/-- Only a parameter function is defined here. Group laws and classification
require additional proofs about actual tensor composition and both actions. -/
def originalDPicParameter1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    Multiplicative ℤ × G1 k :=
  (Multiplicative.ofAdd (dpicResidueShiftIndex1 k x),originalDPicMatrixParameter1 k x)


def originalDPicResidueEndAlgAut2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    End ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) ≃ₐ[k]
      End ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) :=
  shiftedEndAlgAut (R := k) (dpicModuleEquivalence (dgAlgebra (data2 k)) x)
    ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))
    (dpicResidueShiftIndex2 k x) (Classical.choice (dpicResidueShiftIndex2_spec k x))

theorem originalDPicResidueEndAlgAut2_eq_of_iso
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k)))
    (e : (dpicModuleEquivalence (dgAlgebra (data2 k)) x).functor.obj
      ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) ≅
      ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))⟦dpicResidueShiftIndex2 k x⟧) :
    originalDPicResidueEndAlgAut2 k x =
      shiftedEndAlgAut (R := k) (dpicModuleEquivalence (dgAlgebra (data2 k)) x)
        ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))
        (dpicResidueShiftIndex2 k x) e :=
  shiftedEndAlgAut_iso_independent _ _ (originalResidue2_commutativeEnd k) _ _ e

/-- An actual algebra automorphism of the complete residue Ext algebra,
constructed from the genuine original DPic module action and its proved shift. -/
def originalDPicExtAlgAut2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    Truncated k 4 ≃ₐ[k] Truncated k 4 :=
  (originalResidueEndAlgEquiv2 k).trans
    ((originalDPicResidueEndAlgAut2 k x).trans (originalResidueEndAlgEquiv2 k).symm)

def originalDPicMatrixParameter2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) : G2 k :=
  (truncatedAut2 k).symm (originalDPicExtAlgAut2 k x)

theorem originalDPicMatrixParameter2_spec (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    truncatedAut2 k (originalDPicMatrixParameter2 k x) = originalDPicExtAlgAut2 k x :=
  (truncatedAut2 k).apply_symm_apply _

/-- Only a parameter function is defined here. Group laws and classification
require additional proofs about actual tensor composition and both actions. -/
def originalDPicParameter2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    Multiplicative ℤ × G2 k :=
  (Multiplicative.ofAdd (dpicResidueShiftIndex2 k x),originalDPicMatrixParameter2 k x)

end
end MaoLuResidueParameters

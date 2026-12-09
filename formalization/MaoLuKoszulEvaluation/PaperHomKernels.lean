import MaoLuKoszulEvaluation.FullHomKernels

namespace MaoLuKoszulEvaluation
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules
open MaoLuKoszulGenerators MaoLuTiltingAction MaoLuResidueOrbits
noncomputable section
universe u v

def inverseShiftOrbitIso {C : Type u} [Category.{v} C] [HasShift C ℤ]
    (F : C ≌ C) [F.functor.CommShift ℤ] (X : C) (n : ℤ)
    (e : F.functor.obj X ≅ X⟦n⟧) : F.inverse.obj X ≅ X⟦-n⟧ := by
  let h : F.functor.obj (X⟦-n⟧) ≅ X :=
    (F.functor.commShiftIso (-n)).app X ≪≫
      (shiftFunctor C (-n)).mapIso e ≪≫
      (shiftFunctorCompIsoId C n (-n) (by omega)).app X
  exact (F.inverse.mapIso h).symm ≪≫ (F.unitIso.app (X⟦-n⟧)).symm

variable (k : Type) [Field k]

def originalDPicHomKernel1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    Bimod (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3)) :=
  dpicHomKernel (dgAlgebra (data1 k)) x (koszulBimodule1 k)

def originalDPicHomKernel2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    Bimod (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4)) :=
  dpicHomKernel (dgAlgebra (data2 k)) x (koszulBimodule2 k)

/-- The actual A1--Ext bimodule, after forgetting only its right action, is
the residue shifted by the negative of the already proved DPic orbit index. -/
def originalDPicHomKernelShiftIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    (toDerived (dgAlgebra (data1 k))).obj
        (InternalBimodule.toLeftModule (originalDPicHomKernel1 k x)) ≅
      ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))⟦-dpicResidueShiftIndex1 k x⟧ :=
  dpicHomKernelUnderlyingInverseIso (dgAlgebra (data1 k)) x (koszulBimodule1 k) ≪≫
    (dpicModuleEquivalence (dgAlgebra (data1 k)) x).inverse.mapIso (koszulLeftResolutionDerivedIso1 k) ≪≫
    inverseShiftOrbitIso _ _ _ (dpicResidueShiftIndex1_spec k x).some

def originalDPicHomKernelShiftIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    (toDerived (dgAlgebra (data2 k))).obj
        (InternalBimodule.toLeftModule (originalDPicHomKernel2 k x)) ≅
      ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))⟦-dpicResidueShiftIndex2 k x⟧ :=
  dpicHomKernelUnderlyingInverseIso (dgAlgebra (data2 k)) x (koszulBimodule2 k) ≪≫
    (dpicModuleEquivalence (dgAlgebra (data2 k)) x).inverse.mapIso (koszulLeftResolutionDerivedIso2 k) ≪≫
    inverseShiftOrbitIso _ _ _ (dpicResidueShiftIndex2_spec k x).some

def originalDPicExtKernel1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    Bimod (constantAlgebra (R := k) (Truncated k 3)) (constantAlgebra (R := k) (Truncated k 3)) :=
  dpicExtKernel (dgAlgebra (data1 k)) x (koszulBimodule1 k)

def originalDPicExtKernel2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    Bimod (constantAlgebra (R := k) (Truncated k 4)) (constantAlgebra (R := k) (Truncated k 4)) :=
  dpicExtKernel (dgAlgebra (data2 k)) x (koszulBimodule2 k)

end
end MaoLuKoszulEvaluation

import MaoLuDerivedTensor.FieldTensor
import MaoLuTensorSupport.RelativeTensorRightTensor
import MaoLuTensorSupport.ModuleKFlat
import DGAlgebra.ModuleFree

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem field_rightTensor_kFlat {A : DGAlgebra.Algebra k}
    (P : LeftModule A) (hP : IsKFlat P) (V : Complex.{u,u} k) :
    IsKFlat (InternalModule.rightTensor P V) := by
  intro M hM
  exact complexAcyclic_of_iso (relativeTensorRightTensorIso M P V).symm
    (field_tensor_acyclic_of_left _ (hP M hM) V)

theorem field_freeModule_kFlat (A : DGAlgebra.Algebra k) (V : Complex.{u,u} k) :
    IsKFlat (freeModule A V) :=
  field_rightTensor_kFlat (regularModule A) (isKFlat_regularModule A) V

theorem isKFlat_of_moduleIso {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}
    {P Q : LeftModule A} (e : P ≅ Q) (hP : IsKFlat P) : IsKFlat Q := by
  intro M hM
  exact complexAcyclic_of_iso ((relativeTensorCovariant M).mapIso e).symm (hP M hM)

end
end MaoLuDerivedTensor

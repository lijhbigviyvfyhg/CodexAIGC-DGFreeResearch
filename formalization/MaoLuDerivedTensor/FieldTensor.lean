import MaoLuDerivedTensor.FieldContraction
import DGAlgebra.TensorCochain
import MaoLuDGSupport.ComplexSymmetric

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
open CochainComplex.HomComplex
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem field_tensor_delta (K : Complex.{u,u} k) (hK : K.Acyclic) (L : Complex.{u,u} k) :
    δ (-1) 0 (tensorRightCochain (fieldHomotopyCochain K hK) L)=Cochain.ofHom (𝟙 (K ⊗ L)) := by
  have hd := tensorRightCochain_δ (fieldHomotopyCochain K hK) L
  change δ (-1) 0 (tensorRightCochain (fieldHomotopyCochain K hK) L)=
    tensorRightCochain (δ (-1) 0 (fieldHomotopyCochain K hK)) L at hd
  rw [hd,field_delta_homotopy,tensorRightCochain_ofHom,id_whiskerRight]

def fieldTensorContraction (K : Complex.{u,u} k) (hK : K.Acyclic) (L : Complex.{u,u} k) :
    Homotopy (𝟙 (K ⊗ L)) 0 :=
  (Cochain.equivHomotopy _ _).symm ⟨tensorRightCochain (fieldHomotopyCochain K hK) L,by
    rw [field_tensor_delta]
    simp only [Cochain.ofHom_zero,add_zero]⟩

theorem field_tensor_acyclic_of_left (K : Complex.{u,u} k) (hK : K.Acyclic) (L : Complex.{u,u} k) :
    (K ⊗ L).Acyclic := by
  intro q
  apply (exactAt_iff_isZero_homology _ _).2
  apply (IsZero.iff_id_eq_zero _).2
  have he := (fieldTensorContraction K hK L).homologyMap_eq q
  simpa only [homologyMap_id,homologyMap_zero] using he

theorem field_tensor_acyclic_of_right (K L : Complex.{u,u} k) (hL : L.Acyclic) : (K ⊗ L).Acyclic := by
  intro q
  exact (field_tensor_acyclic_of_left L hL K q).of_iso (β_ K L).symm

end
end MaoLuDerivedTensor

import MaoLuDerivedTensor.FieldCycles

namespace MaoLuDerivedTensor
open CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {k : Type u} [Field k]

def fieldHomotopyLinear (K : Complex.{u,u} k) (hK : K.Acyclic) (q p : ℤ) (h : q-1=p) :
    K.X q →ₗ[k] K.X p :=
  (fieldCycleSection K hK p q (by omega)).comp (fieldCycleProjection K hK q)

theorem field_homotopy_identity (K : Complex.{u,u} k) (hK : K.Acyclic) (q : ℤ) (x : K.X q) :
    K.d (q-1) q (fieldHomotopyLinear K hK q (q-1) rfl x)+
      fieldHomotopyLinear K hK (q+1) q (by omega) (K.d q (q+1) x)=x := by
  change K.d (q-1) q (fieldCycleSection K hK (q-1) q (by omega) (fieldCycleProjection K hK q x))+
    fieldCycleSection K hK q (q+1) (by omega) (fieldCycleProjection K hK (q+1) (K.d q (q+1) x))=x
  rw [fieldCycleSection_d,fieldCycleProjection_val,fieldCycleProjection_d,sub_add_cancel]

def fieldHomotopyCochain (K : Complex.{u,u} k) (hK : K.Acyclic) : Cochain K K (-1) :=
  Cochain.mk fun q p h => ModuleCat.ofHom (fieldHomotopyLinear K hK q p (by omega))

theorem field_delta_homotopy (K : Complex.{u,u} k) (hK : K.Acyclic) :
    δ (-1) 0 (fieldHomotopyCochain K hK)=Cochain.ofHom (𝟙 K) := by
  apply Cochain.ext
  intro p q h
  obtain rfl : q=p := by omega
  rw [δ_v (-1) 0 (by omega) _ q q (add_zero q) (q-1) (q+1) (by omega) rfl]
  simp only [Int.negOnePow_zero,one_smul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact field_homotopy_identity K hK q x

def fieldContraction (K : Complex.{u,u} k) (hK : K.Acyclic) : Homotopy (𝟙 K) 0 :=
  (Cochain.equivHomotopy _ _).symm ⟨fieldHomotopyCochain K hK,by
    rw [field_delta_homotopy]
    simp only [Cochain.ofHom_zero,add_zero]⟩

end
end MaoLuDerivedTensor

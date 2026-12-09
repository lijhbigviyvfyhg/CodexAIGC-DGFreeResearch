import MaoLuFreeDiagonal.RawCuts
import MaoLuFreeDiagonal.TensorWordExt

namespace MaoLuFreeDiagonal
open MaoLuDG MaoLuResolution
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]

theorem rawCut_mul_gen (u : A R) (i : Fin 3) (v : A R) :
    rawCut ((u*gen R i) ⊗ₜ[R] v)=rawCut (u ⊗ₜ[R] (gen R i*v))+rawCell i (u ⊗ₜ[R] v) := by
  refine word_induction (P:=fun u =>
    rawCut ((u*gen R i) ⊗ₜ[R] v)=rawCut (u ⊗ₜ[R] (gen R i*v))+rawCell i (u ⊗ₜ[R] v))
      ?_ ?_ ?_ ?_ u
  · simp
  · intro w
    rw [← word_snoc,rawCut_word,rawCut_word,rawWordCut_snoc]
  · intro a b ha hb
    simp only [add_mul,TensorProduct.add_tmul,map_add,ha,hb]
    abel
  · intro r a ha
    simp only [smul_mul_assoc,← TensorProduct.smul_tmul',map_smul,ha,smul_add,RingHom.id_apply]

theorem rawCut_boundaryTerm (i : Fin 3) (x : RawTensor R) :
    rawCut (rawBoundaryTerm i x)=rawCell i x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rw [rawBoundaryTerm_tmul,map_sub,rawCut_mul_gen,add_sub_cancel_left]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem rawCut_boundary (v : Fin 3 → RawTensor R) : rawCut (rawBoundary v)=v := by
  change rawCut (∑ i : Fin 3, rawBoundaryTerm i (v i))=v
  rw [map_sum]
  simp_rw [rawCut_boundaryTerm]
  exact rawCells_sum v

theorem rawBoundary_injective : Function.Injective (rawBoundary (R:=R)) := by
  intro x y h
  have he := congrArg rawCut h
  rw [rawCut_boundary,rawCut_boundary] at he
  exact he

def rawMultiply : RawTensor R →ₗ[R] A R :=
  TensorProduct.lift {
    toFun a := rawLeftMul a
    map_add' a b := by apply LinearMap.ext; intro c; exact add_mul a b c
    map_smul' r a := by apply LinearMap.ext; intro c; exact smul_mul_assoc r a c }

@[simp] theorem rawMultiply_tmul (u v : A R) : rawMultiply (u ⊗ₜ[R] v)=u*v := rfl

theorem rawBoundary_rawCut (x : RawTensor R) :
    rawBoundary (rawCut x)=x-1 ⊗ₜ[R] rawMultiply x := by
  have he : (rawBoundary (R:=R)).comp rawCut=
      LinearMap.id-(TensorProduct.mk R (A R) (A R) 1).comp rawMultiply := by
    apply raw_tensor_word_ext
    intro u v
    change rawBoundary (rawCut (word R u ⊗ₜ[R] word R v))=
      word R u ⊗ₜ[R] word R v-1 ⊗ₜ[R] rawMultiply (word R u ⊗ₜ[R] word R v)
    rw [rawCut_word,rawBoundary_rawWordCut,rawMultiply_tmul]
  exact LinearMap.congr_fun he x

theorem rawMultiply_boundaryTerm (i : Fin 3) (x : RawTensor R) : rawMultiply (rawBoundaryTerm i x)=0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [mul_assoc]
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]

theorem rawMultiply_boundary (v : Fin 3 → RawTensor R) : rawMultiply (rawBoundary v)=0 := by
  change rawMultiply (∑ i : Fin 3, rawBoundaryTerm i (v i))=0
  rw [map_sum]
  simp only [rawMultiply_boundaryTerm,Finset.sum_const_zero]

theorem raw_boundary_exact (x : RawTensor R) : rawMultiply x=0 ↔ ∃ v, rawBoundary v=x := by
  constructor
  · intro h
    refine ⟨rawCut x,?_⟩
    rw [rawBoundary_rawCut,h,TensorProduct.tmul_zero,sub_zero]
  · rintro ⟨v,rfl⟩
    exact rawMultiply_boundary v

end
end MaoLuFreeDiagonal

import MaoLuScalar

namespace MaoLuEnvelope
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem field_baseModule_projective (M : LeftModule (baseAlgebra k)) : IsKProjective M :=
  MaoLuDerivedTensor.isKProjective_of_moduleIso
    (asIso ((freeModuleAdjunction (baseAlgebra k)).counit.app M))
    (MaoLuDerivedTensor.field_freeModule_projective (baseAlgebra k) M.X)

theorem field_module_tensorRight_quasiIso {M N : LeftModule (baseAlgebra k)} (f : M ⟶ N)
    (hf : IsQuasiIso f) (S : Complex.{u,u} k) :
    IsQuasiIso ((InternalModule.rightTensorFunctor S).map f) := by
  let A := baseAlgebra k
  let Q := toModuleHomotopy A
  haveI : IsIso (Q.map f) :=
    (homotopyKProjective_quasiIso_iff_isIso A
      ((isKProjective_iff M).1 (field_baseModule_projective M))
      ((isKProjective_iff N).1 (field_baseModule_projective N)) (Q.map f)).1
      ((toModuleHomotopy_mem_quasiIso_iff A f).2 hf)
  have hh : IsIso (Q.map ((InternalModule.rightTensorFunctor S).map f)) := by
    apply (NatIso.isIso_map_iff (tensorRightHomotopyFactors (A:=A) S) f).1
    change IsIso ((tensorRightHomotopyFunctor (A:=A) S).map (Q.map f))
    infer_instance
  apply (toModuleHomotopy_mem_quasiIso_iff A _).1
  exact (homotopyKProjective_quasiIso_iff_isIso A
    ((isKProjective_iff _).1 (field_baseModule_projective _))
    ((isKProjective_iff _).1 (field_baseModule_projective _)) _).2 hh

theorem field_tensorRight_quasiIso {K L : Complex.{u,u} k} (f : K ⟶ L)
    (hf : QuasiIso f) (S : Complex.{u,u} k) : QuasiIso (f ▷ S) := by
  let g : asBaseModule K ⟶ asBaseModule L := Mod_.Hom.mk' f
    (baseModule_hom_action (M:=asBaseModule K) (N:=asBaseModule L) f)
  have h := field_module_tensorRight_quasiIso g hf S
  change QuasiIso (f ⊗ₘ 𝟙 S) at h
  simpa only [tensorHom_id] using h

theorem field_tensorLeft_quasiIso (K : Complex.{u,u} k) {L P : Complex.{u,u} k}
    (g : L ⟶ P) (hg : QuasiIso g) : QuasiIso (K ◁ g) := by
  haveI : QuasiIso (g ▷ K) := field_tensorRight_quasiIso g hg K
  have he : K ◁ g=(β_ K L).hom ≫ (g ▷ K) ≫ (β_ K P).inv := by
    rw [← BraidedCategory.braiding_naturality_right_assoc,Iso.hom_inv_id,Category.comp_id]
  rw [he]
  exact DGAlgebra.quasiIso_comp _ _

theorem field_tensorMap_quasiIso {K K' L L' : Complex.{u,u} k}
    (f : K ⟶ K') (g : L ⟶ L') (hf : QuasiIso f) (hg : QuasiIso g) :
    QuasiIso (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  haveI : QuasiIso (f ▷ L) := field_tensorRight_quasiIso f hf L
  haveI : QuasiIso (K' ◁ g) := field_tensorLeft_quasiIso K' g hg
  exact DGAlgebra.quasiIso_comp _ _

end
end MaoLuEnvelope

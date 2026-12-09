import DGAlgebra.ModuleCochainComponents
import DGAlgebra.TensorLeftCochain

/-! Signed A-linearity as a whole cochain equation for the actual tensor action. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

theorem isALinear_iff_action_equation {n : ℤ} (f : Cochain M.X N.X n) :
    IsALinear f ↔
      (Cochain.ofHom (actionMap M)).comp f (zero_add n) =
        (tensorLeftCochain A.X f).comp (Cochain.ofHom (actionMap N)) (add_zero n) := by
  constructor
  · intro hf
    apply Cochain.ext
    intro p q hpq
    rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHom_v]
    apply mapBifunctor.hom_ext (K₁ := A.X) (K₂ := M.X) (F := curriedTensor (ModuleCat R))
      (c := ComplexShape.up ℤ)
    intro i j hij
    change i + j = p at hij
    subst p
    rw [← Category.assoc, ← Category.assoc,
      ι_tensorLeftCochain_v A.X f i j (i + j) q (j + n) rfl hpq rfl,
      Linear.units_smul_comp, Category.assoc]
    exact (isALinear_iff_components f).1 hf i j q hpq
  · intro hf
    apply (isALinear_iff_components f).2
    intro i j q h
    have hh := Cochain.congr_v hf (i + j) q h
    rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHom_v] at hh
    have hv := congrArg (fun t => ιTensorObj A.X M.X i j (i + j) rfl ≫ t) hh
    dsimp only at hv
    rw [← Category.assoc, ← Category.assoc,
      ι_tensorLeftCochain_v A.X f i j (i + j) q (j + n) rfl h rfl,
      Linear.units_smul_comp, Category.assoc] at hv
    exact hv

end DGAlgebra

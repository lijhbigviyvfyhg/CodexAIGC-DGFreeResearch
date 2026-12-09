import MaoLuBimoduleBidual.Support.TensorLeftCochainAssociator
import MaoLuBimoduleBidual.Support.InternalTensorModuleRestriction

/-! A homogeneous map commuting with two actions commutes with their actual joined tensor action. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

theorem tensorJoinAction_cochain {K L M N : Complex.{u,u} R} {n : ℤ} (f : Cochain M N n)
    (a : K ⊗ M ⟶ M) (a' : K ⊗ N ⟶ N) (b : L ⊗ M ⟶ M) (b' : L ⊗ N ⟶ N)
    (ha : (Cochain.ofHom a).comp f (zero_add n) =
      (tensorLeftCochain K f).comp (Cochain.ofHom a') (add_zero n))
    (hb : (Cochain.ofHom b).comp f (zero_add n) =
      (tensorLeftCochain L f).comp (Cochain.ofHom b') (add_zero n)) :
    (Cochain.ofHom (InternalModule.tensorJoinAction a b)).comp f (zero_add n) =
      (tensorLeftCochain (K ⊗ L) f).comp
        (Cochain.ofHom (InternalModule.tensorJoinAction a' b')) (add_zero n) := by
  have hb' := congrArg (fun z : Cochain (L ⊗ M) N n => tensorLeftCochain K z) hb
  dsimp only at hb'
  rw [tensorLeftCochain_comp, tensorLeftCochain_comp,
    tensorLeftCochain_ofHom, tensorLeftCochain_ofHom] at hb'
  apply Cochain.ext
  intro p q hpq
  have h₁ := Cochain.congr_v ha p q hpq
  have h₂ := Cochain.congr_v hb' p q hpq
  have h₃ := Cochain.congr_v (tensorLeftCochain_associator K L f) p q hpq
  simp only [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v] at h₁ h₂ h₃
  rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHom_v]
  change ((α_ K L M).hom.f p ≫ (K ◁ b).f p ≫ a.f p) ≫ f.v p q hpq =
    (tensorLeftCochain (K ⊗ L) f).v p q hpq ≫
      ((α_ K L N).hom.f q ≫ (K ◁ b').f q ≫ a'.f q)
  calc
    ((α_ K L M).hom.f p ≫ (K ◁ b).f p ≫ a.f p) ≫ f.v p q hpq =
        (α_ K L M).hom.f p ≫ (K ◁ b).f p ≫ (a.f p ≫ f.v p q hpq) := by
          simp only [Category.assoc]
    _ = (α_ K L M).hom.f p ≫ (K ◁ b).f p ≫
        ((tensorLeftCochain K f).v p q hpq ≫ a'.f q) := by rw [h₁]
    _ = (α_ K L M).hom.f p ≫
        ((K ◁ b).f p ≫ (tensorLeftCochain K f).v p q hpq) ≫ a'.f q := by
          simp only [Category.assoc]
    _ = (α_ K L M).hom.f p ≫
        ((tensorLeftCochain K (tensorLeftCochain L f)).v p q hpq ≫ (K ◁ b').f q) ≫ a'.f q := by rw [h₂]
    _ = ((α_ K L M).hom.f p ≫ (tensorLeftCochain K (tensorLeftCochain L f)).v p q hpq) ≫
        (K ◁ b').f q ≫ a'.f q := by simp only [Category.assoc]
    _ = ((tensorLeftCochain (K ⊗ L) f).v p q hpq ≫ (α_ K L N).hom.f q) ≫
        (K ◁ b').f q ≫ a'.f q := by rw [h₃]
    _ = (tensorLeftCochain (K ⊗ L) f).v p q hpq ≫
        ((α_ K L N).hom.f q ≫ (K ◁ b').f q ≫ a'.f q) := by simp only [Category.assoc]

end DGAlgebra

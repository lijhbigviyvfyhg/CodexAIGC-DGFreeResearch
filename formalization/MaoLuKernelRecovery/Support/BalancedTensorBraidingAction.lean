import MaoLuKernelRecovery.Support.BalancedTensorBraiding

/-! Equivariance of the actual tensor flip for additional left and right actions. -/

universe u v
open CategoryTheory MonoidalCategory BraidedCategory
noncomputable section
namespace DGAlgebra
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

theorem tensorFlip_left_equivariance {P Q S T D : C}
    (π : P ⊗ Q ⟶ T) (πo : Q ⊗ P ⟶ S) (θ : S ⟶ T)
    (a : D ⊗ S ⟶ S) (b : T ⊗ D ⟶ T) (q : Q ⊗ D ⟶ Q)
    (hθ : πo ≫ θ = (β_ Q P).hom ≫ π)
    (ha : (D ◁ πo) ≫ a = (α_ D Q P).inv ≫ ((β_ D Q).hom ≫ q) ▷ P ≫ πo)
    (hb : (π ▷ D) ≫ b = (α_ P Q D).hom ≫ P ◁ q ≫ π) :
    (D ◁ πo) ≫ a ≫ θ = (D ◁ πo) ≫ D ◁ θ ≫ (β_ D T).hom ≫ b := by
  rw [← Category.assoc (D ◁ πo) a θ, ha]
  simp only [Category.assoc]
  rw [hθ, ← whiskerLeft_comp_assoc, hθ, whiskerLeft_comp]
  have hq : (q ▷ P) ≫ (β_ Q P).hom = (β_ (Q ⊗ D) P).hom ≫ P ◁ q :=
    braiding_naturality_left q P
  have hπ : (D ◁ π) ≫ (β_ D T).hom = (β_ D (P ⊗ Q)).hom ≫ (π ▷ D) :=
    braiding_naturality_right D π
  rw [comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% hq, reassoc_of% hπ, hb]
  simpa only [Category.assoc] using congrArg (fun t => t ≫ P ◁ q ≫ π)
    (tensorFlip_left_action_coherence P D Q)

theorem tensorFlip_right_equivariance {P Q S T D : C}
    (π : P ⊗ Q ⟶ T) (πo : Q ⊗ P ⟶ S) (θ : S ⟶ T)
    (a : S ⊗ D ⟶ S) (b : D ⊗ T ⟶ T) (p : D ⊗ P ⟶ P)
    (hθ : πo ≫ θ = (β_ Q P).hom ≫ π)
    (ha : (πo ▷ D) ≫ a = (α_ Q P D).hom ≫ Q ◁ ((β_ P D).hom ≫ p) ≫ πo)
    (hb : (D ◁ π) ≫ b = (α_ D P Q).inv ≫ (p ▷ Q) ≫ π) :
    (πo ▷ D) ≫ a ≫ θ = (πo ▷ D) ≫ (θ ▷ D) ≫ (β_ T D).hom ≫ b := by
  rw [← Category.assoc (πo ▷ D) a θ, ha]
  simp only [Category.assoc]
  rw [hθ, ← comp_whiskerRight_assoc, hθ, comp_whiskerRight]
  have hp : (Q ◁ p) ≫ (β_ Q P).hom = (β_ Q (D ⊗ P)).hom ≫ (p ▷ Q) :=
    braiding_naturality_right Q p
  have hπ : (π ▷ D) ≫ (β_ T D).hom = (β_ (P ⊗ Q) D).hom ≫ D ◁ π :=
    braiding_naturality_left π D
  rw [whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hp, reassoc_of% hπ, hb]
  simpa only [Category.assoc] using congrArg (fun t => t ≫ (p ▷ Q) ≫ π)
    (tensorFlip_right_action_coherence P D Q)

end DGAlgebra

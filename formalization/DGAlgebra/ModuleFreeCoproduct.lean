import DGAlgebra.ModuleFreeProjective

/-! Arbitrary free DG modules are K-projective, without flatness assumptions on the DG algebra. -/

universe u

open CategoryTheory HomologicalComplex MonoidalCategory Limits

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R]

theorem complexCoproduct_d_zero {S : Type u} (K : S → Complex.{u, u} R)
    (hK : ∀ (s : S) (i j : ℤ), (K s).d i j = 0) (i j : ℤ) :
    (∐ K).d i j = 0 := by
  apply Cofan.IsColimit.hom_ext
    (isColimitOfHasCoproductOfPreservesColimit
      (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i) K)
  intro s
  change (Sigma.ι K s).f i ≫ (∐ K).d i j = (Sigma.ι K s).f i ≫ 0
  rw [(Sigma.ι K s).comm, hK, zero_comp, comp_zero]

theorem complexCoproduct_component_projective {S : Type u} (K : S → Complex.{u, u} R)
    [∀ (s : S) (i : ℤ), Projective ((K s).X i)] (i : ℤ) : Projective ((∐ K).X i) := by
  letI (s : S) : Projective ((K s).X i) := inferInstance
  have hp : Projective (∐ fun s : S => (K s).X i) := inferInstance
  exact Projective.of_iso
    (PreservesCoproduct.iso (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i) K).symm
      hp

variable (A : Algebra R)

theorem isKProjective_freeGradedModule {S : Type u} (degree : S → ℤ) :
    IsKProjective (freeGradedModule A degree) := by
  let K : S → Complex.{u, u} R := fun s => (𝟙_ (Complex R))⟦-degree s⟧
  letI (s : S) (i : ℤ) : Projective ((K s).X i) := by
    change Projective (((single (ModuleCat R) (ComplexShape.up ℤ) 0).obj (𝟙_ (ModuleCat R))).X
      (i + -degree s))
    exact singleModule_component_projective (𝟙_ (ModuleCat R)) 0 _
  letI (i : ℤ) : Projective ((∐ K).X i) := complexCoproduct_component_projective K i
  change IsKProjective (freeModule A (∐ K))
  apply isKProjective_freeModule A
  apply complexCoproduct_d_zero K
  intro s i j
  change (-degree s).negOnePow •
    (((single (ModuleCat R) (ComplexShape.up ℤ) 0).obj (𝟙_ (ModuleCat R))).d
      (i + -degree s) (j + -degree s)) = 0
  rw [single_obj_d, smul_zero]

theorem IsFreeModule.isKProjective {M : LeftModule A} (hM : IsFreeModule A M) :
    IsKProjective M := by
  obtain ⟨S, degree, ⟨e⟩⟩ := hM
  apply (isKProjective_iff M).2
  exact (homotopyKProjective A).prop_of_iso ((toModuleHomotopy A).mapIso e)
    ((isKProjective_iff _).1 (isKProjective_freeGradedModule A degree))

end DGAlgebra

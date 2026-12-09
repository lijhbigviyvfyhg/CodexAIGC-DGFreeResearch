import DGAlgebra.ModuleFreeHomotopy
import DGAlgebra.ModuleFreeGraded
import DGAlgebra.ModuleResolvingSubcategory
import DGAlgebra.ProjectiveZeroDifferential
import Mathlib.Algebra.Category.ModuleCat.Projective

/-! K-projectivity of free DG modules induced from projective complexes with zero differential. -/

universe u

open CategoryTheory HomologicalComplex MonoidalCategory

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

theorem isKProjective_freeModule (K : Complex.{u, u} R) [∀ i : ℤ, Projective (K.X i)]
    (hK : ∀ i j : ℤ, K.d i j = 0) : IsKProjective (freeModule A K) := by
  apply (isKProjective_iff _).2
  rintro ⟨N⟩ hN
  have hNX (i : ℤ) : N.X.ExactAt i :=
    (exactAt_iff_isZero_homology N.X i).2 (hN i)
  haveI : Subsingleton ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj N.X) := by
    apply subsingleton_of_forall_eq 0
    intro f
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map_surjective f
    obtain ⟨hh⟩ := homotopy_zero_of_projective_components hK hNX f
    simpa only [Functor.map_zero] using HomotopyCategory.eq_of_homotopy f 0 hh
  let e : ((toModuleHomotopy A).obj (freeModule A K) ⟶ (toModuleHomotopy A).obj N) ≃
      ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj K ⟶
        (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj N.X) :=
    (freeModuleHomotopyAdjunction A).homEquiv
      ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj K)
      ((toModuleHomotopy A).obj N)
  exact e.subsingleton

theorem singleModule_component_projective (P : ModuleCat.{u} R) [Projective P] (n i : ℤ) :
    Projective (((single (ModuleCat R) (ComplexShape.up ℤ) n).obj P).X i) := by
  by_cases hi : i = n
  · subst i
    exact Projective.of_iso (singleObjXSelf (ComplexShape.up ℤ) n P).symm inferInstance
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) n P i hi).projective

theorem isKProjective_freeSingle (P : ModuleCat.{u} R) [Projective P] (n : ℤ) :
    IsKProjective (freeModule A ((single (ModuleCat R) (ComplexShape.up ℤ) n).obj P)) := by
  letI (i : ℤ) : Projective (((single (ModuleCat R) (ComplexShape.up ℤ) n).obj P).X i) :=
    singleModule_component_projective P n i
  exact isKProjective_freeModule A _ (fun _ _ => single_obj_d _ _ _ _ _)

theorem isKProjective_regularModule : IsKProjective (regularModule A) := by
  have h := isKProjective_freeSingle A (𝟙_ (ModuleCat R)) 0
  change IsKProjective (freeModule A (𝟙_ (Complex R))) at h
  apply (isKProjective_iff _).2
  exact (homotopyKProjective A).prop_of_iso
    ((toModuleHomotopy A).mapIso (freeModuleUnitIsoRegular A)) ((isKProjective_iff _).1 h)

theorem isKProjective_shiftRegularModule (n : ℤ) :
    IsKProjective (shiftModule (regularModule A) n) :=
  isKProjective_shift A _ (isKProjective_regularModule A) n

end DGAlgebra

import MaoLuDGSupport.InjectiveZeroDifferential
import MaoLuDGSupport.ModuleCofreeNullHomotopy
import MaoLuDGSupport.ModuleCofreeAdjunction
import DGAlgebra.ModuleKResolving

universe u
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

theorem isKInjective_cofreeModule (I : Complex.{u, u} R) [∀ i : ℤ, Injective (I.X i)]
    (hI : ∀ i j : ℤ, I.d i j = 0) : IsKInjective (cofreeModule A I) := by
  apply (isKInjective_iff _).2
  rintro ⟨N⟩ hN
  apply subsingleton_of_forall_eq 0
  intro f
  obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
  let adj := cofreeModuleAdjunction A
  let g : N.X ⟶ I := (adj.homEquiv N I).symm f
  have hN' (i : ℤ) : N.X.ExactAt i := (exactAt_iff_isZero_homology N.X i).2 (hN i)
  have hg := homotopy_zero_of_injective_components hI hN' g
  have hf := moduleForgetAdjunction_transpose_nullHomotopic adj g hg
  have he : adj.homEquiv N I g = f := (adj.homEquiv N I).apply_symm_apply f
  rw [he] at hf
  simpa only [Functor.map_zero] using (toModuleHomotopy_map_eq_iff A f 0).2 hf

theorem singleModule_component_injective (J : ModuleCat.{u} R) [Injective J] (n i : ℤ) :
    Injective (((single (ModuleCat R) (ComplexShape.up ℤ) n).obj J).X i) := by
  by_cases hi : i = n
  · subst i
    exact Injective.of_iso (singleObjXSelf (ComplexShape.up ℤ) n J).symm inferInstance
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) n J i hi).injective

theorem isKInjective_cofreeSingle (J : ModuleCat.{u} R) [Injective J] (n : ℤ) :
    IsKInjective (cofreeModule A ((single (ModuleCat R) (ComplexShape.up ℤ) n).obj J)) := by
  letI (i : ℤ) : Injective (((single (ModuleCat R) (ComplexShape.up ℤ) n).obj J).X i) :=
    singleModule_component_injective J n i
  apply isKInjective_cofreeModule
  intro i j
  exact single_obj_d (ComplexShape.up ℤ) n J i j

end DGAlgebra

import DGAlgebra.ModuleFreeAdjunction
import DGAlgebra.ModuleLinear
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Adjunction.Limits

/-! Free DG modules, their linear universal property, and the regular module. -/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

abbrev freeModuleFunctor : Complex R ⥤ LeftModule A :=
  InternalModule.freeFunctor A.X

abbrev freeModule (K : Complex R) : LeftModule A :=
  (freeModuleFunctor A).obj K

def freeModuleAdjunction : freeModuleFunctor A ⊣ forgetModule A :=
  InternalModule.freeAdjunction A.X

def freeModuleHomLinearEquiv (K : Complex R) (M : LeftModule A) :
    (freeModule A K ⟶ M) ≃ₗ[R] (K ⟶ M.X) :=
  { InternalModule.freeHomEquiv A.X K M with
    map_add' := by
      intro f g
      change InternalModule.freeUnit A.X K ≫ (f + g).hom = _
      rw [leftModule_add_hom, Preadditive.comp_add]
      rfl
    map_smul' := by
      intro r f
      change InternalModule.freeUnit A.X K ≫ (r • f).hom = _
      rw [leftModule_smul_hom, Linear.comp_smul]
      rfl }

def freeModuleUnitIsoRegular : freeModule A (𝟙_ (Complex R)) ≅ regularModule A :=
  InternalModule.rightTensorUnitIso (regularModule A)

def regularModuleHomLinearEquiv (M : LeftModule A) :
    (regularModule A ⟶ M) ≃ₗ[R] ((𝟙_ (Complex R)) ⟶ M.X) :=
  (Linear.homCongr R (freeModuleUnitIsoRegular A).symm (Iso.refl M)).trans
    (freeModuleHomLinearEquiv A (𝟙_ (Complex R)) M)

instance freeModuleFunctor_additive : (freeModuleFunctor A).Additive where
  map_add := by
    intro K L f g
    apply Mod_.hom_ext
    change (𝟙 A.X) ⊗ₘ (f + g) = (𝟙 A.X) ⊗ₘ f + (𝟙 A.X) ⊗ₘ g
    simp only [id_tensorHom, MonoidalPreadditive.whiskerLeft_add]

instance freeModuleFunctor_linear : (freeModuleFunctor A).Linear R where
  map_smul f r := by
    apply (freeModuleHomLinearEquiv A _ _).injective
    rw [LinearEquiv.map_smul]
    change InternalModule.freeUnit A.X _ ≫ ((freeModuleFunctor A).map (r • f)).hom =
      r • (InternalModule.freeUnit A.X _ ≫ ((freeModuleFunctor A).map f).hom)
    rw [InternalModule.freeUnit_naturality, InternalModule.freeUnit_naturality,
      Linear.smul_comp]

instance freeModuleFunctor_preservesColimits :
    Limits.PreservesColimitsOfSize.{u, u} (freeModuleFunctor A) := by
  infer_instance

end DGAlgebra

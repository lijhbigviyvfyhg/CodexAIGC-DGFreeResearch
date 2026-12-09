import MaoLuDGSupport.ModuleCofreeInjective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

universe u
open CategoryTheory HomologicalComplex Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def baseOpcycleInjectiveComplex (K : Complex.{u, u} R) : Complex.{u, u} R where
  X n := Injective.under (K.opcycles n)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

instance baseOpcycleInjectiveComplex_component_injective (K : Complex.{u, u} R) (n : ℤ) :
    Injective ((baseOpcycleInjectiveComplex K).X n) :=
  inferInstanceAs (Injective (Injective.under (K.opcycles n)))

def baseOpcycleInjectiveMap (K : Complex.{u, u} R) : K ⟶ baseOpcycleInjectiveComplex K where
  f n := K.pOpcycles n ≫ Injective.ι (K.opcycles n)
  comm' i j _ := by
    change (_ ≫ (0 : (baseOpcycleInjectiveComplex K).X i ⟶ _)) =
      K.d i j ≫ (K.pOpcycles j ≫ Injective.ι (K.opcycles j))
    rw [comp_zero, ← Category.assoc, K.d_pOpcycles, zero_comp]

theorem baseOpcycleInjectiveMap_opcycles (K : Complex.{u, u} R) (n : ℤ) :
    opcyclesMap (baseOpcycleInjectiveMap K) n =
      Injective.ι (K.opcycles n) ≫ (baseOpcycleInjectiveComplex K).pOpcycles n := by
  apply (cancel_epi (K.pOpcycles n)).1
  rw [p_opcyclesMap]
  exact Category.assoc _ _ _

instance baseOpcycleInjectiveMap_opcycles_mono (K : Complex.{u, u} R) (n : ℤ) :
    Mono (opcyclesMap (baseOpcycleInjectiveMap K) n) := by
  let I := baseOpcycleInjectiveComplex K
  letI : IsIso (I.pOpcycles n) := I.isIso_pOpcycles (n - 1) n (by simp) rfl
  rw [baseOpcycleInjectiveMap_opcycles]
  infer_instance

instance baseOpcycleInjectiveMap_homology_mono (K : Complex.{u, u} R) (n : ℤ) :
    Mono (homologyMap (baseOpcycleInjectiveMap K) n) :=
  mono_of_mono_fac (homologyι_naturality (baseOpcycleInjectiveMap K) n)

variable {A : Algebra R}

def moduleOpcycleCofree (M : LeftModule A) : LeftModule A :=
  cofreeModule A (baseOpcycleInjectiveComplex M.X)

def moduleOpcycleCofreeMap (M : LeftModule A) : M ⟶ moduleOpcycleCofree M :=
  (cofreeModuleAdjunction A).homEquiv M _ (baseOpcycleInjectiveMap M.X)

theorem moduleOpcycleCofreeMap_counit (M : LeftModule A) :
    (moduleOpcycleCofreeMap M).hom ≫
      (cofreeModuleAdjunction A).counit.app (baseOpcycleInjectiveComplex M.X) =
        baseOpcycleInjectiveMap M.X := by
  have h := ((cofreeModuleAdjunction A).homEquiv M _).symm_apply_apply (baseOpcycleInjectiveMap M.X)
  rw [Adjunction.homEquiv_counit] at h
  exact h

instance moduleOpcycleCofreeMap_opcycles_mono (M : LeftModule A) (n : ℤ) :
    Mono (opcyclesMap (moduleOpcycleCofreeMap M).hom n) := by
  have h := congrArg (fun f => opcyclesMap f n) (moduleOpcycleCofreeMap_counit M)
  dsimp only at h
  rw [opcyclesMap_comp] at h
  exact mono_of_mono_fac h

instance moduleOpcycleCofreeMap_homology_mono (M : LeftModule A) (n : ℤ) :
    Mono (homologyMap (moduleOpcycleCofreeMap M).hom n) := by
  have h := congrArg (fun f => homologyMap f n) (moduleOpcycleCofreeMap_counit M)
  dsimp only at h
  rw [homologyMap_comp] at h
  exact mono_of_mono_fac h

theorem isKInjective_moduleOpcycleCofree (M : LeftModule A) : IsKInjective (moduleOpcycleCofree M) :=
  isKInjective_cofreeModule A (baseOpcycleInjectiveComplex M.X) (fun _ _ => rfl)

end DGAlgebra


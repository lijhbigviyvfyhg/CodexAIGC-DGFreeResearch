import MaoLuDGSupport.BaseModuleEquivalence
import MaoLuDGSupport.ModuleKInjectiveResolution
import MaoLuTensorSupport.RelativeTensorQuasiIso

universe u
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def IsComplexKInjective (I : Complex.{u,u} R) : Prop :=
  ∀ N : Complex.{u,u} R, N.Acyclic → Subsingleton
    ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj N ⟶
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj I)

theorem isComplexKInjective_of_baseModule {I : LeftModule (baseAlgebra R)} (hI : IsKInjective I) :
    IsComplexKInjective I.X := by
  intro N hN
  have hfree : (freeModule (baseAlgebra R) N).X.Acyclic :=
    complexAcyclic_of_iso (asIso ((freeModuleAdjunction (baseAlgebra R)).unit.app N)).symm hN
  have hfree' : moduleAcyclic (baseAlgebra R)
      ((toModuleHomotopy (baseAlgebra R)).obj (freeModule (baseAlgebra R) N)) :=
    (moduleAcyclic_iff_underlying _).2 hfree
  letI : Subsingleton ((freeModuleHomotopyFunctor (baseAlgebra R)).obj
      ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj N) ⟶
        (toModuleHomotopy (baseAlgebra R)).obj I) :=
    (isKInjective_iff I).1 hI _ hfree'
  exact ((freeModuleHomotopyAdjunction (baseAlgebra R)).homEquiv
    ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj N)
      ((toModuleHomotopy (baseAlgebra R)).obj I)).symm.subsingleton

theorem isKInjective_baseModule_iff (I : LeftModule (baseAlgebra R)) :
    IsKInjective I ↔ IsComplexKInjective I.X := by
  refine ⟨isComplexKInjective_of_baseModule, ?_⟩
  intro hI
  apply (isKInjective_iff I).2
  rintro ⟨N⟩ hN
  constructor
  intro f g
  apply (forgetModuleHomotopyFunctor (baseAlgebra R)).map_injective
  exact (hI N.X ((moduleAcyclic_iff_underlying _).1 hN)).elim _ _

structure ComplexKInjectiveResolution (K : Complex.{u,u} R) where
  target : Complex.{u,u} R
  map : K ⟶ target
  injective : IsComplexKInjective target
  quasiIso : QuasiIso map

def complexKInjectiveResolution (K : Complex.{u,u} R) : ComplexKInjectiveResolution K where
  target := (moduleKInjectiveResolution (asBaseModule K)).target.X
  map := (moduleKInjectiveResolution (asBaseModule K)).map.hom
  injective := isComplexKInjective_of_baseModule (moduleKInjectiveResolution (asBaseModule K)).injective
  quasiIso := (moduleKInjectiveResolution (asBaseModule K)).quasiIso

end DGAlgebra

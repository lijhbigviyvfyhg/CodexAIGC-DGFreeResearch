import DGAlgebra.ModuleHomRightShift
import DGAlgebra.ModuleAcyclic

/-! K-injectivity and K-projectivity defined by the actual A-linear Hom complex. -/

universe u

open CategoryTheory HomologicalComplex Limits

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleHom_homology_isZero_iff (M N : LeftModule A) (n : ℤ) :
    IsZero ((moduleHomComplex M N).homology n) ↔
      Subsingleton ((toModuleHomotopy A).obj M ⟶
        (toModuleHomotopy A).obj (shiftModule N n)) :=
  ModuleCat.isZero_iff_subsingleton.trans
    (moduleHomCohomologyEquivShiftedHom M N n).toEquiv.subsingleton_congr

theorem moduleHom_zero_homology_isZero_iff (M N : LeftModule A) :
    IsZero ((moduleHomComplex M N).homology 0) ↔
      Subsingleton ((toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj N) :=
  ModuleCat.isZero_iff_subsingleton.trans
    (nativeModuleZeroCohomologyLinearEquivHomotopy M N).toEquiv.subsingleton_congr

theorem moduleHom_acyclic_iff (M N : LeftModule A) :
    (moduleHomComplex M N).Acyclic ↔
      ∀ n : ℤ, Subsingleton ((toModuleHomotopy A).obj M ⟶
        (toModuleHomotopy A).obj (shiftModule N n)) := by
  simp only [HomologicalComplex.acyclic_iff, HomologicalComplex.exactAt_iff_isZero_homology,
    moduleHom_homology_isZero_iff]

theorem moduleAcyclic_shiftModule (M : LeftModule A)
    (hM : moduleAcyclic A ((toModuleHomotopy A).obj M)) (n : ℤ) :
    moduleAcyclic A ((toModuleHomotopy A).obj (shiftModule M n)) :=
  (moduleAcyclic A).prop_of_iso (((toModuleHomotopy A).commShiftIso n).symm.app M)
    ((moduleAcyclic A).le_shift n _ hM)

def IsKInjective (I : LeftModule A) : Prop :=
  ∀ N : LeftModule A, moduleAcyclic A ((toModuleHomotopy A).obj N) →
    (moduleHomComplex N I).Acyclic

def IsKProjective (P : LeftModule A) : Prop :=
  ∀ N : LeftModule A, moduleAcyclic A ((toModuleHomotopy A).obj N) →
    (moduleHomComplex P N).Acyclic

def homotopyKInjective (A : Algebra R) : ObjectProperty (ModuleHomotopyCategory A) :=
  fun I => ∀ N : ModuleHomotopyCategory A, moduleAcyclic A N → Subsingleton (N ⟶ I)

def homotopyKProjective (A : Algebra R) : ObjectProperty (ModuleHomotopyCategory A) :=
  fun P => ∀ N : ModuleHomotopyCategory A, moduleAcyclic A N → Subsingleton (P ⟶ N)

theorem isKProjective_iff (P : LeftModule A) :
    IsKProjective P ↔ homotopyKProjective A ((toModuleHomotopy A).obj P) := by
  constructor
  · rintro hP ⟨N⟩ hN
    exact (moduleHom_zero_homology_isZero_iff P N).1
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hP N hN 0))
  · intro hP N hN
    apply (moduleHom_acyclic_iff P N).2
    intro n
    exact hP _ (moduleAcyclic_shiftModule N hN n)

theorem isKInjective_iff (I : LeftModule A) :
    IsKInjective I ↔ homotopyKInjective A ((toModuleHomotopy A).obj I) := by
  constructor
  · rintro hI ⟨N⟩ hN
    exact (moduleHom_zero_homology_isZero_iff N I).1
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hI N hN 0))
  · intro hI N hN
    apply (moduleHom_acyclic_iff N I).2
    intro n
    haveI : Subsingleton (((toModuleHomotopy A).obj N)⟦-n⟧ ⟶ (toModuleHomotopy A).obj I) :=
      hI _ ((moduleAcyclic A).le_shift (-n) _ hN)
    let e : (((toModuleHomotopy A).obj N)⟦-n⟧ ⟶ (toModuleHomotopy A).obj I) ≃
        ((toModuleHomotopy A).obj N ⟶ ((toModuleHomotopy A).obj I)⟦n⟧) :=
      (shiftEquiv' (ModuleHomotopyCategory A) (-n) n (neg_add_cancel n)).toAdjunction.homEquiv
        ((toModuleHomotopy A).obj N) ((toModuleHomotopy A).obj I)
    haveI : Subsingleton ((toModuleHomotopy A).obj N ⟶ ((toModuleHomotopy A).obj I)⟦n⟧) :=
      e.symm.subsingleton
    constructor
    intro f g
    apply (cancel_mono (((toModuleHomotopy A).commShiftIso n).hom.app I)).1
    exact (inferInstance : Subsingleton
      ((toModuleHomotopy A).obj N ⟶ ((toModuleHomotopy A).obj I)⟦n⟧)).elim _ _

structure KInjectiveResolution (M : LeftModule A) where
  target : LeftModule A
  map : M ⟶ target
  injective : IsKInjective target
  quasiIso : IsQuasiIso map

structure KProjectiveResolution (M : LeftModule A) where
  source : LeftModule A
  map : source ⟶ M
  projective : IsKProjective source
  quasiIso : IsQuasiIso map

def HasEnoughKInjectives (A : Algebra R) : Prop :=
  ∀ M : LeftModule A, Nonempty (KInjectiveResolution M)

def HasEnoughKProjectives (A : Algebra R) : Prop :=
  ∀ M : LeftModule A, Nonempty (KProjectiveResolution M)

end DGAlgebra

import MaoLuDGSupport.ModuleProductCochain
import DGAlgebra.ModuleResolvingSubcategory

universe u
open CategoryTheory HomologicalComplex Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {S : Type u}
  (M : S → LeftModule A)

def homotopyModuleProductFan : Fan (fun s => (toModuleHomotopy A).obj (M s)) :=
  Fan.mk ((toModuleHomotopy A).obj (moduleProduct M))
    (fun s => (toModuleHomotopy A).map (moduleProductπ M s))

def homotopyModuleProductIsLimit : IsLimit (homotopyModuleProductFan M) := by
  refine mkFanLimit (homotopyModuleProductFan M)
    (fun c => (toModuleHomotopy A).map (Pi.lift
      (fun s => (toModuleHomotopy A).preimage (c.proj s)))) ?_ ?_
  · intro c s
    change (toModuleHomotopy A).map _ ≫ (toModuleHomotopy A).map (Pi.π M s) = c.proj s
    rw [← Functor.map_comp, Pi.lift_π, Functor.map_preimage]
  · intro c m hm
    obtain ⟨m, rfl⟩ := (toModuleHomotopy A).map_surjective m
    apply (toModuleHomotopy_map_eq_iff A _ _).2
    apply moduleProduct_homotopic
    intro s
    apply (toModuleHomotopy_map_eq_iff A _ _).1
    rw [Functor.map_comp, Pi.lift_π, Functor.map_preimage]
    exact hm s

instance toModuleHomotopy_preservesProduct :
    PreservesLimit (Discrete.functor M) (toModuleHomotopy A) :=
  preservesLimit_of_preserves_limit_cone (productIsProduct M)
    ((isLimitMapConeFanMkEquiv (toModuleHomotopy A) M (moduleProductπ M)).symm
      (homotopyModuleProductIsLimit M))

instance toModuleHomotopy_preservesProductsOfShape :
    PreservesLimitsOfShape (Discrete S) (toModuleHomotopy A) :=
  preservesLimitsOfShape_of_discrete _

theorem isKInjective_moduleProduct (hM : ∀ s, IsKInjective (M s)) :
    IsKInjective (moduleProduct M) := by
  apply (isKInjective_iff _).2
  rintro ⟨N⟩ hN
  apply subsingleton_of_forall_eq 0
  intro f
  apply Fan.IsLimit.hom_ext (homotopyModuleProductIsLimit M)
  intro s
  exact ((isKInjective_iff (M s)).1 (hM s) _ hN).elim _ _

abbrev moduleSequenceProduct (P : ℕ → LeftModule A) : LeftModule A :=
  moduleProduct (fun n : ULift.{u} ℕ => P n.down)

def moduleSequenceπ (P : ℕ → LeftModule A) (n : ℕ) : moduleSequenceProduct P ⟶ P n :=
  moduleProductπ (fun n : ULift.{u} ℕ => P n.down) ⟨n⟩

def moduleInverseSequenceShift (P : ℕ → LeftModule A) (f : ∀ n, P (n + 1) ⟶ P n) :
    moduleSequenceProduct P ⟶ moduleSequenceProduct P :=
  Pi.lift (fun n : ULift.{u} ℕ => moduleSequenceπ P (n.down + 1) ≫ f n.down)

@[simp, reassoc]
theorem moduleInverseSequenceShift_π (P : ℕ → LeftModule A)
    (f : ∀ n, P (n + 1) ⟶ P n) (n : ℕ) :
    moduleInverseSequenceShift P f ≫ moduleSequenceπ P n = moduleSequenceπ P (n + 1) ≫ f n :=
  Pi.lift_π _ _

end DGAlgebra

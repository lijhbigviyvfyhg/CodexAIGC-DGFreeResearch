import DGAlgebra.ModuleFreeLift
import DGAlgebra.ModuleCoproducts
import DGAlgebra.ModuleFreeCoproduct
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-! Free covers surjective on cycles, for unbounded DG modules. -/

universe u
open CategoryTheory HomologicalComplex MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def unitToModule (X : ModuleCat.{u} R) (x : X) : (𝟙_ (ModuleCat R)) ⟶ X :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)

abbrev baseCycleIndex (K : Complex.{u,u} R) := Σ i : ℤ, K.cycles i

abbrev baseCycleSingle (K : Complex.{u,u} R) (s : baseCycleIndex K) : Complex.{u,u} R :=
  (single (ModuleCat R) (ComplexShape.up ℤ) s.1).obj (𝟙_ (ModuleCat R))

def baseCycleSingleMap (K : Complex.{u,u} R) (s : baseCycleIndex K) : baseCycleSingle K s ⟶ K :=
  mkHomFromSingle (unitToModule (K.cycles s.1) s.2 ≫ K.iCycles s.1)
    (fun j _ => by rw [Category.assoc, K.iCycles_d, comp_zero])

def baseCycleFreeComplex (K : Complex.{u,u} R) : Complex.{u,u} R := ∐ baseCycleSingle K

def baseCycleFreeMap (K : Complex.{u,u} R) : baseCycleFreeComplex K ⟶ K :=
  Sigma.desc (baseCycleSingleMap K)

def baseCycleFreeGenerator (K : Complex.{u,u} R) (i : ℤ) (x : K.cycles i) :
    (𝟙_ (ModuleCat R)) ⟶ (baseCycleFreeComplex K).X i :=
  (singleObjXSelf (ComplexShape.up ℤ) i (𝟙_ (ModuleCat R))).inv ≫
    (Sigma.ι (baseCycleSingle K) ⟨i, x⟩).f i

theorem baseCycleFreeGenerator_closed (K : Complex.{u,u} R) (i : ℤ) (x : K.cycles i) :
    baseCycleFreeGenerator K i x ≫ (baseCycleFreeComplex K).d i (i + 1) = 0 := by
  change ((singleObjXSelf (ComplexShape.up ℤ) i (𝟙_ (ModuleCat R))).inv ≫
    (Sigma.ι (baseCycleSingle K) ⟨i, x⟩).f i) ≫ (∐ baseCycleSingle K).d i (i + 1) = 0
  rw [Category.assoc, (Sigma.ι (baseCycleSingle K) ⟨i, x⟩).comm]
  change _ ≫ ((single (ModuleCat R) (ComplexShape.up ℤ) i).obj
    (𝟙_ (ModuleCat R))).d i (i + 1) ≫ _ = 0
  rw [single_obj_d, zero_comp, comp_zero]

def baseCycleFreeLiftCycle (K : Complex.{u,u} R) (i : ℤ) (x : K.cycles i) :
    (𝟙_ (ModuleCat R)) ⟶ (baseCycleFreeComplex K).cycles i :=
  (baseCycleFreeComplex K).liftCycles (baseCycleFreeGenerator K i x) (i + 1) (by simp)
    (baseCycleFreeGenerator_closed K i x)

theorem baseCycleFreeLiftCycle_map (K : Complex.{u,u} R) (i : ℤ) (x : K.cycles i) :
    baseCycleFreeLiftCycle K i x ≫ cyclesMap (baseCycleFreeMap K) i =
      unitToModule (K.cycles i) x := by
  apply (cancel_mono (K.iCycles i)).1
  rw [Category.assoc, cyclesMap_i, ← Category.assoc]
  change ((baseCycleFreeComplex K).liftCycles _ _ _ _ ≫
    (baseCycleFreeComplex K).iCycles i) ≫ (baseCycleFreeMap K).f i = _
  rw [liftCycles_i]
  change ((singleObjXSelf (ComplexShape.up ℤ) i (𝟙_ (ModuleCat R))).inv ≫
    (Sigma.ι (baseCycleSingle K) ⟨i, x⟩).f i) ≫
      (Sigma.desc (baseCycleSingleMap K)).f i = _
  rw [Category.assoc, complexCoproduct_ι_desc_f]
  change _ ≫ (mkHomFromSingle (unitToModule (K.cycles i) x ≫ K.iCycles i) _).f i = _
  rw [mkHomFromSingle_f, Iso.inv_hom_id_assoc]

theorem baseCycleFreeMap_cycles_surjective (K : Complex.{u,u} R) (i : ℤ) :
    Function.Surjective (cyclesMap (baseCycleFreeMap K) i) := by
  intro x
  refine ⟨baseCycleFreeLiftCycle K i x (1 : R), ?_⟩
  have h := congrArg (fun f : (𝟙_ (ModuleCat R)) ⟶ K.cycles i => f (1 : R))
    (baseCycleFreeLiftCycle_map K i x)
  change cyclesMap (baseCycleFreeMap K) i (baseCycleFreeLiftCycle K i x (1 : R)) =
    LinearMap.toSpanSingleton R (K.cycles i) x 1 at h
  simpa only [LinearMap.toSpanSingleton_one] using h

instance baseCycleFreeMap_cycles_epi (K : Complex.{u,u} R) (i : ℤ) :
    Epi (cyclesMap (baseCycleFreeMap K) i) :=
  (ModuleCat.epi_iff_surjective _).2 (baseCycleFreeMap_cycles_surjective K i)

variable (A : Algebra R)

def moduleCycleFree (M : LeftModule A) : LeftModule A :=
  freeModule A (baseCycleFreeComplex M.X)

def moduleCycleFreeMap (M : LeftModule A) : moduleCycleFree A M ⟶ M :=
  InternalModule.freeLift A.X (baseCycleFreeMap M.X)

instance moduleCycleFreeMap_cycles_epi (M : LeftModule A) (i : ℤ) :
    Epi (cyclesMap (moduleCycleFreeMap A M).hom i) := by
  have h : InternalModule.freeUnit A.X (baseCycleFreeComplex M.X) ≫
      (moduleCycleFreeMap A M).hom = baseCycleFreeMap M.X :=
    InternalModule.freeUnlift_lift A.X (baseCycleFreeMap M.X)
  have hc := congrArg (fun f => cyclesMap f i) h
  dsimp only at hc
  rw [cyclesMap_comp] at hc
  exact epi_of_epi_fac hc

def shiftedUnitSingleIso (i : ℤ) :
    (𝟙_ (Complex R))⟦-i⟧ ≅
      (single (ModuleCat R) (ComplexShape.up ℤ) i).obj (𝟙_ (ModuleCat R)) :=
  ((CochainComplex.singleFunctors (ModuleCat R)).shiftIso (-i) i 0 (neg_add_cancel i)).app
    (𝟙_ (ModuleCat R))

theorem isFreeModule_moduleCycleFree (M : LeftModule A) : IsFreeModule A (moduleCycleFree A M) := by
  refine ⟨baseCycleIndex M.X, fun s => s.1, ⟨?_⟩⟩
  change freeModule A (∐ fun s : baseCycleIndex M.X => (𝟙_ (Complex R))⟦-s.1⟧) ≅
    freeModule A (∐ baseCycleSingle M.X)
  exact (freeModuleFunctor A).mapIso (Sigma.mapIso (fun s => shiftedUnitSingleIso (R := R) s.1))

instance moduleCycleFreeMap_homology_epi (M : LeftModule A) (i : ℤ) :
    Epi (homologyMap (moduleCycleFreeMap A M).hom i) :=
  epi_of_epi_fac (homologyπ_naturality (moduleCycleFreeMap A M).hom i)

theorem isKProjective_moduleCycleFree (M : LeftModule A) : IsKProjective (moduleCycleFree A M) := by
  exact IsFreeModule.isKProjective A (isFreeModule_moduleCycleFree A M)

end DGAlgebra

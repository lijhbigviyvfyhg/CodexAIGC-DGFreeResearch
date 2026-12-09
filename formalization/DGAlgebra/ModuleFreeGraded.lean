import DGAlgebra.ModuleFree
import DGAlgebra.ModuleShiftStructure
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! Free DG modules on a graded set, with their coproduct universal property. -/

universe u

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

def freeModuleShiftUnitIso (n : ℤ) :
    freeModule A ((𝟙_ (Complex R))⟦n⟧) ≅ shiftModule (regularModule A) n :=
  shiftModuleIso (regularModule A) n

def freeGradedModule {S : Type u} (degree : S → ℤ) : LeftModule A :=
  freeModule A (∐ fun s : S => (𝟙_ (Complex R))⟦-degree s⟧)

def freeGradedModuleι {S : Type u} (degree : S → ℤ) (s : S) :
    shiftModule (regularModule A) (-degree s) ⟶ freeGradedModule A degree :=
  (freeModuleShiftUnitIso A (-degree s)).inv ≫
    (freeModuleFunctor A).map (Sigma.ι (fun t : S => (𝟙_ (Complex R))⟦-degree t⟧) s)

def freeGradedModuleCofan {S : Type u} (degree : S → ℤ) :
    Cofan (fun s : S => shiftModule (regularModule A) (-degree s)) :=
  Cofan.mk (freeGradedModule A degree) (freeGradedModuleι A degree)

def freeGradedModule_isColimit {S : Type u} (degree : S → ℤ) :
    IsColimit (freeGradedModuleCofan A degree) := by
  let X : S → Complex R := fun s => (𝟙_ (Complex R))⟦-degree s⟧
  let e (s : S) := freeModuleShiftUnitIso A (-degree s)
  let c : Cofan (fun s => freeModule A (X s)) :=
    Cofan.mk (freeModule A (∐ X)) (fun s => (freeModuleFunctor A).map (Sigma.ι X s))
  let hc : IsColimit c := isColimitOfHasCoproductOfPreservesColimit (freeModuleFunctor A) X
  refine mkCofanColimit (freeGradedModuleCofan A degree)
    (fun t => hc.desc (Cofan.mk t.pt (fun s => (e s).hom ≫ t.inj s))) ?_ ?_
  · intro t s
    change ((e s).inv ≫ c.inj s) ≫ hc.desc _ = _
    rw [Category.assoc, Cofan.IsColimit.inj_desc _ hc s]
    change (e s).inv ≫ ((e s).hom ≫ t.inj s) = t.inj s
    exact Iso.inv_hom_id_assoc (e s) _
  · intro t m hm
    apply Cofan.IsColimit.hom_ext hc
    intro s
    change c.inj s ≫ m = c.inj s ≫ hc.desc (Cofan.mk t.pt (fun s => (e s).hom ≫ t.inj s))
    rw [Cofan.IsColimit.inj_desc _ hc s]
    change c.inj s ≫ m = (e s).hom ≫ t.inj s
    apply (cancel_epi (e s).inv).1
    rw [Iso.inv_hom_id_assoc]
    exact (Category.assoc _ _ _).symm.trans (hm s)

theorem freeGradedModule_hasCoproduct {S : Type u} (degree : S → ℤ) :
    HasCoproduct (fun s : S => shiftModule (regularModule A) (-degree s)) :=
  ⟨⟨freeGradedModuleCofan A degree, freeGradedModule_isColimit A degree⟩⟩

def IsFreeModule (M : LeftModule A) : Prop :=
  ∃ (S : Type u) (degree : S → ℤ), Nonempty (freeGradedModule A degree ≅ M)

end DGAlgebra

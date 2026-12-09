import DGAlgebra.ModuleHomological
import DGAlgebra.ModuleHomRightShift
import DGAlgebra.ModuleShiftForget

/-! Naturality of all-degree cohomology under DG-module shifts. -/

universe u
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def complexCohomologyShiftIso (n q : ℤ) :
    CategoryTheory.shiftFunctor (Complex.{u,u} R) n ⋙
      homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) q ≅
        homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) (q + n) :=
  Functor.shiftIso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0) n q (q + n) (add_comm n q)

variable (A : Algebra R)

def moduleCohomologyShiftIso (n q : ℤ) :
    CategoryTheory.shiftFunctor (LeftModule A) n ⋙ moduleCohomology A q ≅ moduleCohomology A (q + n) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((forgetModule A).commShiftIso n)
      (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) q) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (forgetModule A) (complexCohomologyShiftIso n q)

def homotopyCohomologyShiftFactors (n q : ℤ) :
    toModuleHomotopy A ⋙
      (CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) n ⋙ homotopyModuleCohomology A q) ≅
        toModuleHomotopy A ⋙ homotopyModuleCohomology A (q + n) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((toModuleHomotopy A).commShiftIso n).symm
      (homotopyModuleCohomology A q) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (CategoryTheory.shiftFunctor (LeftModule A) n)
      (homotopyModuleCohomologyFactors A q) ≪≫
    moduleCohomologyShiftIso A n q ≪≫ (homotopyModuleCohomologyFactors A (q + n)).symm

def homotopyModuleCohomologyShiftIso (n q : ℤ) :
    CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) n ⋙ homotopyModuleCohomology A q ≅
      homotopyModuleCohomology A (q + n) :=
  NatIso.ofComponents (fun X => by
    rcases X with ⟨M⟩
    exact (homotopyCohomologyShiftFactors A n q).app M) (by
    rintro ⟨M⟩ ⟨N⟩ f
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
    exact (homotopyCohomologyShiftFactors A n q).hom.naturality f)

theorem homotopyModuleCohomology_shiftMap_mono {X Y : ModuleHomotopyCategory A}
    (f : X ⟶ Y) (n q : ℤ) [Mono ((homotopyModuleCohomology A (q + n)).map f)] :
    Mono ((homotopyModuleCohomology A q).map
      ((CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) n).map f)) := by
  let e := homotopyModuleCohomologyShiftIso A n q
  have hm : (homotopyModuleCohomology A q).map
      ((CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) n).map f) =
      (e.app X).hom ≫ (homotopyModuleCohomology A (q + n)).map f ≫ (e.app Y).inv := by
    apply (cancel_mono (e.app Y).hom).1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using e.hom.naturality f
  rw [hm]
  infer_instance

end DGAlgebra

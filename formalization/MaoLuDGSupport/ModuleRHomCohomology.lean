import MaoLuDGSupport.ModuleRHomCovariantTriangulated
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

universe u v
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

def projectiveDerivedSectionHomLinearEquiv (X : HomotopyDerived A)
    (M : ModuleHomotopyCategory A) :
    ((projectiveDerivedSection A).obj X ⟶ M) ≃ₗ[R] (X ⟶ (homotopyToDerived A).obj M) :=
  (homotopyKProjectiveDerivedHomEquiv A (projectiveDerivedSection_projective A X)).trans
    (Linear.homCongr R ((projectiveDerivedSectionCounitIso A).app X)
      (Iso.refl ((homotopyToDerived A).obj M)))

theorem projectiveDerivedSectionHomLinearEquiv_apply (X : HomotopyDerived A)
    (M : ModuleHomotopyCategory A) (f : (projectiveDerivedSection A).obj X ⟶ M) :
    projectiveDerivedSectionHomLinearEquiv A X M f =
      projectiveDerivedSectionHomEquiv A X M f := rfl

variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def RHomBookStrictComputationIso (M N : LeftModule A) :
    ((RHomBook A).obj (Opposite.op ((strictToHomotopyDerived A).obj M)) ).obj
        ((strictToHomotopyDerived A).obj N) ≅
      DerivedCategory.Q.obj (moduleHomComplex
        (((projectiveDerivedSection A).obj ((strictToHomotopyDerived A).obj M)).as) N) :=
  ((RHomBookFactors A).app (Opposite.op ((strictToHomotopyDerived A).obj M))).app
      ((toModuleHomotopy A).obj N) ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat R)).app _

def RHomBookStrictCohomologyIso (M N : LeftModule A) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat R) n).obj
        (((RHomBook A).obj (Opposite.op ((strictToHomotopyDerived A).obj M))).obj
          ((strictToHomotopyDerived A).obj N)) ≅
      (moduleHomComplex
        (((projectiveDerivedSection A).obj ((strictToHomotopyDerived A).obj M)).as) N).homology n :=
  (DerivedCategory.homologyFunctor (ModuleCat R) n).mapIso (RHomBookStrictComputationIso A M N) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat R) n).app _

def RHomBookZeroCohomologyEquivHom (M N : LeftModule A) :
    (DerivedCategory.homologyFunctor (ModuleCat R) 0).obj
        (((RHomBook A).obj (Opposite.op ((strictToHomotopyDerived A).obj M))).obj
          ((strictToHomotopyDerived A).obj N)) ≃ₗ[R]
      ((strictToHomotopyDerived A).obj M ⟶ (strictToHomotopyDerived A).obj N) :=
  (RHomBookStrictCohomologyIso A M N 0).toLinearEquiv.trans
    ((nativeModuleZeroCohomologyLinearEquivHomotopy _ N).trans
      (projectiveDerivedSectionHomLinearEquiv A _ ((toModuleHomotopy A).obj N)))

def RHomBookCohomologyEquivShiftedHom (M N : LeftModule A) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat R) n).obj
        (((RHomBook A).obj (Opposite.op ((strictToHomotopyDerived A).obj M))).obj
          ((strictToHomotopyDerived A).obj N)) ≃ₗ[R]
      ((strictToHomotopyDerived A).obj M ⟶ ((strictToHomotopyDerived A).obj N)⟦n⟧) :=
  (RHomBookStrictCohomologyIso A M N n).toLinearEquiv.trans
    ((moduleHomCohomologyEquivShiftedHom _ N n).trans
      ((projectiveDerivedSectionHomLinearEquiv A _ ((toModuleHomotopy A).obj (shiftModule N n))).trans
        (Linear.homCongr R (Iso.refl _)
          (((strictToHomotopyDerived A).commShiftIso n).app N))))

def RHomBookCohomologyEquivHom (X Y : HomotopyDerived A) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat R) n).obj
        (((RHomBook A).obj (Opposite.op X)).obj Y) ≃ₗ[R] (X ⟶ Y⟦n⟧) := by
  letI : (strictToHomotopyDerived A).EssSurj :=
    inferInstanceAs ((toModuleHomotopy A ⋙ homotopyToDerived A).EssSurj)
  let M := (strictToHomotopyDerived A).objPreimage X
  let N := (strictToHomotopyDerived A).objPreimage Y
  let eM : (strictToHomotopyDerived A).obj M ≅ X :=
    (strictToHomotopyDerived A).objObjPreimageIso X
  let eN : (strictToHomotopyDerived A).obj N ≅ Y :=
    (strictToHomotopyDerived A).objObjPreimageIso Y
  let e : ((RHomBook A).obj (Opposite.op X)).obj Y ≅
      ((RHomBook A).obj (Opposite.op ((strictToHomotopyDerived A).obj M))).obj
        ((strictToHomotopyDerived A).obj N) :=
    ((RHomBook A).mapIso eM.op).app Y ≪≫
      ((RHomBook A).obj (Opposite.op ((strictToHomotopyDerived A).obj M))).mapIso eN.symm
  exact ((DerivedCategory.homologyFunctor (ModuleCat R) n).mapIso e).toLinearEquiv.trans
    ((RHomBookCohomologyEquivShiftedHom A M N n).trans
      (Linear.homCongr R eM ((shiftFunctor (HomotopyDerived A) n).mapIso eN)))

def RHomBookCohomologyZeroEquivHom (X Y : HomotopyDerived A) :
    (DerivedCategory.homologyFunctor (ModuleCat R) 0).obj
        (((RHomBook A).obj (Opposite.op X)).obj Y) ≃ₗ[R] (X ⟶ Y) := by
  letI : (strictToHomotopyDerived A).EssSurj :=
    inferInstanceAs ((toModuleHomotopy A ⋙ homotopyToDerived A).EssSurj)
  let M := (strictToHomotopyDerived A).objPreimage X
  let N := (strictToHomotopyDerived A).objPreimage Y
  let eM : (strictToHomotopyDerived A).obj M ≅ X :=
    (strictToHomotopyDerived A).objObjPreimageIso X
  let eN : (strictToHomotopyDerived A).obj N ≅ Y :=
    (strictToHomotopyDerived A).objObjPreimageIso Y
  let e : ((RHomBook A).obj (Opposite.op X)).obj Y ≅
      ((RHomBook A).obj (Opposite.op ((strictToHomotopyDerived A).obj M))).obj
        ((strictToHomotopyDerived A).obj N) :=
    ((RHomBook A).mapIso eM.op).app Y ≪≫
      ((RHomBook A).obj (Opposite.op ((strictToHomotopyDerived A).obj M))).mapIso eN.symm
  exact ((DerivedCategory.homologyFunctor (ModuleCat R) 0).mapIso e).toLinearEquiv.trans
    ((RHomBookZeroCohomologyEquivHom A M N).trans (Linear.homCongr R eM eN))

end DGAlgebra

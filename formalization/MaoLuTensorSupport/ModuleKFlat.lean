import MaoLuTensorSupport.RelativeTensorTriangulated
import DGAlgebra.ModuleAcyclic
import MaoLuDGSupport.RelativeTensorRegular

universe u
open CategoryTheory HomologicalComplex Limits
open CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def IsKFlat (P : LeftModule A) : Prop :=
  ∀ M : RightModule A, M.X.Acyclic → (relativeTensor M P).Acyclic

def IsRightKFlat (M : RightModule A) : Prop :=
  ∀ N : LeftModule A, N.X.Acyclic → (relativeTensor M N).Acyclic

def homotopyKFlat (A : Algebra R) : ObjectProperty (ModuleHomotopyCategory A) :=
  fun P => ∀ M : RightModule A, M.X.Acyclic →
    HomotopyCategory.subcategoryAcyclic (ModuleCat R) ((relativeTensorHomotopyCovariant M).obj P)

theorem isKFlat_iff (P : LeftModule A) :
    IsKFlat P ↔ homotopyKFlat A ((toModuleHomotopy A).obj P) := by
  constructor
  · intro h M hM
    exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt (relativeTensor M P)).2
      (h M hM)
  · intro h M hM
    exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt (relativeTensor M P)).1
      (h M hM)

instance homotopyKFlat_isoClosed : (homotopyKFlat A).IsClosedUnderIsomorphisms where
  of_iso e hP M hM := (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).prop_of_iso
    ((relativeTensorHomotopyCovariant M).mapIso e) (hP M hM)

instance homotopyKFlat_shift : (homotopyKFlat A).IsStableUnderShift ℤ :=
  ⟨fun n => ⟨by
    intro P hP M hM
    exact (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).prop_of_iso
      (((relativeTensorHomotopyCovariant M).commShiftIso n).symm.app P)
      ((HomotopyCategory.subcategoryAcyclic (ModuleCat R)).le_shift n _ (hP M hM))⟩⟩

instance homotopyKFlat_triangulated : (homotopyKFlat A).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun M _ =>
    (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).prop_of_isZero
      ((relativeTensorHomotopyCovariant M).map_isZero (isZero_zero _))⟩
  toIsStableUnderShift := homotopyKFlat_shift
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ M hM =>
    (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).ext_of_isTriangulatedClosed₂
      ((relativeTensorHomotopyCovariant M).mapTriangle.obj T)
      ((relativeTensorHomotopyCovariant M).map_distinguished T hT) (h₁ M hM) (h₃ M hM))

theorem complexAcyclic_of_iso {K L : Complex.{u, u} R} (e : K ≅ L) (hL : L.Acyclic) : K.Acyclic := by
  intro n
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
  exact ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n).mapIso e).isZero_iff.2
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hL n))

theorem isKFlat_regularModule (A : Algebra R) : IsKFlat (regularModule A) :=
  fun M hM => complexAcyclic_of_iso (relativeTensorRegularIso M) hM

theorem isRightKFlat_rightRegularModule (A : Algebra R) : IsRightKFlat (rightRegularModule A) :=
  fun N hN => complexAcyclic_of_iso (regularRelativeTensorIso N) hN

theorem isKFlat_shift (P : LeftModule A) (hP : IsKFlat P) (n : ℤ) : IsKFlat (shiftModule P n) := by
  apply (isKFlat_iff _).2
  exact (homotopyKFlat A).prop_of_iso (((toModuleHomotopy A).commShiftIso n).symm.app P)
    ((homotopyKFlat A).le_shift n _ ((isKFlat_iff P).1 hP))

theorem isKFlat_cone {P Q : LeftModule A} (f : P ⟶ Q) (hP : IsKFlat P) (hQ : IsKFlat Q) :
    IsKFlat (moduleCone f) := by
  apply (isKFlat_iff _).2
  exact (homotopyKFlat A).ext_of_isTriangulatedClosed₃
    (homotopyStandardTriangle f) (moduleStandardTriangle_distinguished f)
    ((isKFlat_iff P).1 hP) ((isKFlat_iff Q).1 hQ)

end DGAlgebra

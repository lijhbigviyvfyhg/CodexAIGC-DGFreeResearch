import DGAlgebra.ModuleLinear
import DGAlgebra.ModuleTensor
import DGAlgebra.ShiftCompatibility
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Shifting DG modules by tensoring with a shifted tensor unit

The signed tensor/shift comparison identifies the underlying complex with
the usual cohomological shift. The coherent `HasShift` structure and descent
through A-linear homotopies are separate obligations.
-/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

def tensorShiftFunctor (n : ℤ) : LeftModule A ⥤ LeftModule A :=
  InternalModule.rightTensorFunctor ((𝟙_ (Complex.{u, u} R))⟦n⟧)

def tensorShiftUnderlyingIso (M : LeftModule A) (n : ℤ) :
    ((tensorShiftFunctor A n).obj M).X ≅ M.X⟦n⟧ :=
  CochainComplex.mapBifunctorShift₂Iso M.X (𝟙_ (Complex.{u, u} R))
      (curriedTensor (ModuleCat R)) n ≪≫
    (shiftFunctor (Complex.{u, u} R) n).mapIso (ρ_ M.X)

theorem tensorShiftUnderlyingIso_naturality {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    ((tensorShiftFunctor A n).map f).hom ≫ (tensorShiftUnderlyingIso A N n).hom =
      (tensorShiftUnderlyingIso A M n).hom ≫ (shiftFunctor (Complex.{u, u} R) n).map f.hom := by
  dsimp only [tensorShiftUnderlyingIso, Iso.trans_hom, Functor.mapIso_hom]
  change mapBifunctorMap f.hom (𝟙 ((𝟙_ (Complex.{u, u} R))⟦n⟧))
      (curriedTensor (ModuleCat R)) (ComplexShape.up ℤ) ≫ _ = _
  rw [← Category.assoc, CochainComplex.mapBifunctorShift₂Iso_hom_naturality_left,
    Category.assoc, ← Functor.map_comp]
  have h : mapBifunctorMap f.hom (𝟙 (𝟙_ (Complex.{u, u} R)))
      (curriedTensor (ModuleCat R)) (ComplexShape.up ℤ) ≫ (ρ_ N.X).hom =
        (ρ_ M.X).hom ≫ f.hom := by
    change f.hom ▷ (𝟙_ (Complex.{u, u} R)) ≫ (ρ_ N.X).hom = _
    exact rightUnitor_naturality f.hom
  rw [h, Functor.map_comp, Category.assoc]

def tensorShiftForgetIso (n : ℤ) :
    tensorShiftFunctor A n ⋙ forgetModule A ≅
      forgetModule A ⋙ shiftFunctor (Complex.{u, u} R) n :=
  NatIso.ofComponents (fun M => tensorShiftUnderlyingIso A M n)
    (by intro M N f; exact tensorShiftUnderlyingIso_naturality A f n)

instance tensorShiftFunctor_additive (n : ℤ) : (tensorShiftFunctor A n).Additive where
  map_add := by
    intro M N f g
    apply Mod_.hom_ext
    change (f.hom + g.hom) ⊗ₘ (𝟙 ((𝟙_ (Complex.{u, u} R))⟦n⟧)) =
      (f.hom ⊗ₘ 𝟙 ((𝟙_ (Complex.{u, u} R))⟦n⟧)) +
        (g.hom ⊗ₘ 𝟙 ((𝟙_ (Complex.{u, u} R))⟦n⟧))
    simp

instance complexShift_linear (n : ℤ) : (shiftFunctor (Complex.{u, u} R) n).Linear R where
  map_smul f r := by
    apply HomologicalComplex.Hom.ext
    funext p
    rfl

instance tensorShiftFunctor_linear (n : ℤ) : (tensorShiftFunctor A n).Linear R := by
  letI : (tensorShiftFunctor A n ⋙ forgetModule A).Linear R :=
    Functor.linear_of_iso R (tensorShiftForgetIso A n).symm
  constructor
  intro M N f r
  apply (forgetModule A).map_injective
  have h := (tensorShiftFunctor A n ⋙ forgetModule A).map_smul r f
  simpa only [Functor.comp_map, ← (forgetModule A).map_smul] using h

theorem tensorShiftFunctor_quasiIso_iff {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    IsQuasiIso ((tensorShiftFunctor A n).map f) ↔ IsQuasiIso f := by
  change QuasiIso ((tensorShiftFunctor A n).map f).hom ↔ QuasiIso f.hom
  calc
    _ ↔ QuasiIso (((tensorShiftFunctor A n).map f).hom ≫
        (tensorShiftUnderlyingIso A N n).hom) := (quasiIso_iff_comp_right _ _).symm
    _ ↔ QuasiIso ((tensorShiftUnderlyingIso A M n).hom ≫
        (shiftFunctor (Complex.{u, u} R) n).map f.hom) := by
      rw [tensorShiftUnderlyingIso_naturality]
    _ ↔ QuasiIso ((shiftFunctor (Complex.{u, u} R) n).map f.hom) :=
      quasiIso_iff_comp_left _ _
    _ ↔ QuasiIso f.hom := CochainComplex.quasiIso_shift_iff f.hom n

end DGAlgebra

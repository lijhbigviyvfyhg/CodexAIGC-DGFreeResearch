import MaoLuTensorSupport.ModuleRightKFlat

universe u v₁ v₂ u₁ u₂
open CategoryTheory HomologicalComplex
open CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra

theorem triangulated_map_trW {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    [Limits.HasZeroObject C] [Limits.HasZeroObject D] [Pretriangulated C] [Pretriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (hF : ∀ X, P X → Q (F.obj X)) {X Y : C} (f : X ⟶ Y) (hf : P.trW f) :
    Q.trW (F.map f) := by
  obtain ⟨Z, g, h, hT, hZ⟩ := hf
  exact ObjectProperty.trW.mk Q (F.map_distinguished (Triangle.mk f g h) hT) (hF Z hZ)

variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleAcyclic_iff_underlying (M : ModuleHomotopyCategory A) :
    moduleAcyclic A M ↔ M.as.X.Acyclic := by
  constructor
  · intro h n
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      (((homotopyModuleCohomologyFactors A n).app M.as).isZero_iff.1 (h n))
  · intro h n
    exact ((homotopyModuleCohomologyFactors A n).app M.as).isZero_iff.2
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h n))

theorem rightModuleInverse_acyclic (P : LeftModule (oppositeAlgebra A)) (hP : P.X.Acyclic) :
    ((rightModuleOppositeEquivalence A).inverse.obj P).X.Acyclic :=
  complexAcyclic_of_iso
    ((forgetModule (oppositeAlgebra A)).mapIso ((rightModuleOppositeEquivalence A).counitIso.app P)) hP

theorem relativeTensorHomotopyCovariant_quasiIso (M : RightModule A) (hM : IsRightKFlat M)
    {N N' : ModuleHomotopyCategory A} (f : N ⟶ N') (hf : homotopyQuasiIsomorphisms A f) :
    HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ)
      ((relativeTensorHomotopyCovariant M).map f) := by
  rw [HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W]
  apply triangulated_map_trW (relativeTensorHomotopyCovariant M) (moduleAcyclic A)
    (HomotopyCategory.subcategoryAcyclic (ModuleCat R)) ?_ f
    (by rwa [← homotopyQuasiIsomorphisms_eq_acyclic_trW])
  intro N hN
  exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt _).2
    (hM N.as ((moduleAcyclic_iff_underlying N).1 hN))

theorem relativeTensorHomotopyFlip_quasiIso (N : ModuleHomotopyCategory A) (hN : homotopyKFlat A N)
    {M M' : ModuleHomotopyCategory (oppositeAlgebra A)} (f : M ⟶ M')
    (hf : homotopyQuasiIsomorphisms (oppositeAlgebra A) f) :
    HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ)
      (((relativeTensorHomotopyFunctor A).flip.obj N).map f) := by
  rw [HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W]
  apply triangulated_map_trW ((relativeTensorHomotopyFunctor A).flip.obj N)
    (moduleAcyclic (oppositeAlgebra A)) (HomotopyCategory.subcategoryAcyclic (ModuleCat R)) ?_ f
    (by rwa [← homotopyQuasiIsomorphisms_eq_acyclic_trW])
  intro M hM
  exact hN ((rightModuleOppositeEquivalence A).inverse.obj M.as)
    (rightModuleInverse_acyclic M.as ((moduleAcyclic_iff_underlying M).1 hM))

theorem relativeTensorCovariant_quasiIso (M : RightModule A) (hM : IsRightKFlat M)
    {N N' : LeftModule A} (f : N ⟶ N') (hf : IsQuasiIso f) :
    QuasiIso ((relativeTensorCovariant M).map f) := by
  apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1
  exact relativeTensorHomotopyCovariant_quasiIso M hM ((toModuleHomotopy A).map f)
    ((toModuleHomotopy_mem_quasiIso_iff A f).2 hf)

end DGAlgebra




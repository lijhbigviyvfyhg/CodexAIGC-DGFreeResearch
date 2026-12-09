import MaoLuExactModels.OrdinaryDerivedConditions

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance regularOrdinaryDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

def regularOrdinaryZeroMap :
    (ordinaryComplex (regularModule (constantAlgebra (R := R) S))).X 0 ⟶ ModuleCat.of S S :=
  ModuleCat.ofHom
    (X := (ordinaryComplex (regularModule (constantAlgebra (R := R) S))).X 0) (Y := ModuleCat.of S S) {
      toFun := fun x => x.val
      map_add' _ _ := rfl
      map_smul' s x := by
        change (scalarLinear (regularModule (constantAlgebra S)) 0 s x).val=s*x.val
        change (actionComponent (regularModule (constantAlgebra S)) 0 0 0 (zero_add 0)
          (scalarElement s ⊗ₜ[R] x)).val=s*x.val
        rw [constantRegular_component]
        rfl }

def regularOrdinaryZeroIso :
    (ordinaryComplex (regularModule (constantAlgebra (R := R) S))).X 0 ≅ ModuleCat.of S S := by
  letI : IsIso (regularOrdinaryZeroMap (R := R) (S := S)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro x y h
      exact Subtype.ext h
    · intro s
      exact ⟨⟨s,by intro h; exact (h rfl).elim⟩,rfl⟩
  exact asIso (regularOrdinaryZeroMap (R := R) (S := S))

theorem regularOrdinary_supported :
    MaoLuLocalTilting.SupportedAt (ordinaryComplex (regularModule (constantAlgebra (R := R) S))) 0 := by
  intro i hi
  letI : Subsingleton ((ordinaryComplex (regularModule (constantAlgebra (R := R) S))).X i) :=
    ⟨fun x y => (zeroPiece_eq_zero S i hi x).trans (zeroPiece_eq_zero S i hi y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

def regularOrdinaryStalkIso : ordinaryComplex (regularModule (constantAlgebra (R := R) S)) ≅
    (single (ModuleCat S) (ComplexShape.up ℤ) 0).obj (ModuleCat.of S S) :=
  MaoLuLocalTilting.supportedAtSingleIso _ 0 regularOrdinary_supported ≪≫
    (single (ModuleCat S) (ComplexShape.up ℤ) 0).mapIso regularOrdinaryZeroIso

def regularDerivedOrdinaryIso : ordinaryDerivedEquivalence.functor.obj
    ((toDerived (constantAlgebra (R := R) S)).obj (regularModule (constantAlgebra S))) ≅
      (DerivedCategory.Q (C := ModuleCat S)).obj
        ((single (ModuleCat S) (ComplexShape.up ℤ) 0).obj (ModuleCat.of S S)) :=
  ordinaryDerivedEquivalenceFactors.app _ ≪≫ DerivedCategory.Q.mapIso regularOrdinaryStalkIso

end
end MaoLuExactModels

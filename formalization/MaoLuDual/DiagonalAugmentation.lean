import MaoLuDual.FiniteCellProjective
import MaoLuBimod.DerivedEnveloping
import DGAlgebra.ModuleFree

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod DGAlgebra
open CochainComplex.HomComplex
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 500000

/-- The regular enveloping module maps to the diagonal by the genuine free-module adjunction. -/
def diagonalGeneratorMap (A : DGAlgebra.Algebra R) : regularModule (enveloping A A) ⟶ diagonal A :=
  (freeModuleUnitIsoRegular (enveloping A A)).inv ≫
    InternalModule.freeLift (enveloping A A).X (M:=diagonal A) (unitMorphism A).hom

theorem regular_op_action_unit (A : DGAlgebra.Algebra R) :
    A.X ◁ (unitMorphism A).hom ≫ rightAsLeftAction (Bimod.regular A)=(ρ_ A.X).hom := by
  change A.X ◁ η[A.X] ≫ (β_ A.X A.X).hom ≫ multiplication A=_
  rw [BraidedCategory.braiding_naturality_right_assoc,Mon_Class.one_mul,braiding_leftUnitor]

theorem diagonalGeneratorMap_hom (A : DGAlgebra.Algebra R) :
    (diagonalGeneratorMap A).hom=multiplication A := by
  change (ρ_ (A.X ⊗ A.X)).inv ≫
    ((A.X ⊗ A.X) ◁ (unitMorphism A).hom ≫
      ((α_ A.X A.X A.X).hom ≫ A.X ◁ rightAsLeftAction (Bimod.regular A) ≫ multiplication A))=_
  change (ρ_ (A.X ⊗ A.X)).inv ≫ (A.X ⊗ A.X) ◁ (unitMorphism A).hom ≫
    (α_ A.X A.X A.X).hom ≫ A.X ◁ rightAsLeftAction (Bimod.regular A) ≫ multiplication A=_
  rw [associator_naturality_right_assoc,← whiskerLeft_comp_assoc,regular_op_action_unit A]
  have hc : (ρ_ (A.X ⊗ A.X)).inv ≫ (α_ A.X A.X (𝟙_ (DGAlgebra.Complex R))).hom ≫
      A.X ◁ (ρ_ A.X).hom=𝟙 (A.X ⊗ A.X) := by monoidal_coherence
  simpa only [Category.assoc,Category.id_comp] using congrArg (fun f => f ≫ multiplication A) hc

theorem diagonalLeftMap_multiplication (A : DGAlgebra.Algebra R) :
    (envelopingLeftMap A A).hom ≫ multiplication A=𝟙 A.X := by
  rw [envelopingLeftMap_hom,Category.assoc,Mon_Class.mul_one,Iso.inv_hom_id]

theorem diagonalRightMap_multiplication (A : DGAlgebra.Algebra R) :
    (envelopingRightMap A A).hom ≫ multiplication A=𝟙 A.X := by
  rw [envelopingRightMap_hom,Category.assoc,Mon_Class.one_mul,Iso.inv_hom_id]
  rfl

theorem diagonalGenerator_oddDifference (A : DGAlgebra.Algebra R) (x : A.X.X 1) :
    (diagonalGeneratorMap A).hom.f 1 (oddDifference A x)=0 := by
  rw [diagonalGeneratorMap_hom]
  change (multiplication A).f 1
    ((envelopingLeftMap A A).hom.f 1 x-(envelopingRightMap A A).hom.f 1 x)=0
  rw [map_sub]
  have hl := congrArg (fun f : A.X ⟶ A.X => f.f 1 x) (diagonalLeftMap_multiplication A)
  have hr := congrArg (fun f : A.X ⟶ A.X => f.f 1 x) (diagonalRightMap_multiplication A)
  exact (congrArg₂ (fun a b : A.X.X 1 => a-b) hl hr).trans (sub_self x)

end
end MaoLuDual

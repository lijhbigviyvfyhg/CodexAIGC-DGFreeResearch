import MaoLuScalar.Extension
import MaoLuScalar.RestrictionTensorGeneric

namespace MaoLuScalar
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def extensionUnitBimod (f : A ⟶ B) (M : LeftModule A) :
    InternalModule.toBimodObj A M ⟶ Restriction.restrictLeftObj f
      ((scalarBimodule f).tensorBimod (InternalModule.toBimodObj A M)) :=
  scalarUnitBimodGeneric f (InternalModule.toBimodObj A M)

def extensionUnit (f : A ⟶ B) (M : LeftModule A) : M ⟶ (restrictScalars f).obj (extendObj f M) :=
  (InternalModule.fromBimod A).map (extensionUnitBimod f M)

theorem extensionUnit_hom (f : A ⟶ B) (M : LeftModule A) :
    (extensionUnit f M).hom=extensionUnitHom f M :=
  scalarUnitBimodGeneric_hom f (InternalModule.toBimodObj A M)

end
end MaoLuScalar

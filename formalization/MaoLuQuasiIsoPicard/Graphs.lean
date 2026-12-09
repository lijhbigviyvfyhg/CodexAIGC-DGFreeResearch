import MaoLuQuasiIsoPicard.FlatUnit

namespace MaoLuQuasiIsoPicard
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open MaoLuScalar
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def graph (f : A ⟶ B) : Bimod B A := scalarBimodule f
def reverseGraph (f : A ⟶ B) : Bimod A B := Restriction.restrictLeftObj f (Bimod.regular B)
def doubleRestriction (f : A ⟶ B) : Bimod A A := Restriction.restrictLeftObj f (graph f)

def graphReverseTensorIso (f : A ⟶ B) :
    (reverseGraph f).tensorBimod (graph f) ≅ doubleRestriction f :=
  DGAlgebra.InternalBimodule.restrictLeftTensorIso f (Bimod.regular B) (graph f) ≪≫
    (DGAlgebra.InternalBimodule.restrictLeft f).mapIso (Bimod.leftUnitorBimod (graph f))

def graphScalarMap (f : A ⟶ B) : Bimod.regular A ⟶ doubleRestriction f := scalarRegularMap f

theorem graphScalarMap_quasiIso (f : A ⟶ B) (hf : QuasiIso f.hom) :
    QuasiIso (graphScalarMap f).hom := hf

def graphReverseTensorDerivedIso (f : A ⟶ B) (hf : QuasiIso f.hom) :
    (MaoLuBimod.toDerivedBimodule A A).obj ((reverseGraph f).tensorBimod (graph f)) ≅
      (MaoLuBimod.toDerivedBimodule A A).obj (Bimod.regular A) := by
  letI : IsIso ((MaoLuBimod.toDerivedBimodule A A).map (graphScalarMap f)) :=
    (MaoLuBimod.toDerivedBimodule_map_isIso_iff A A _).2 (graphScalarMap_quasiIso f hf)
  exact (MaoLuBimod.toDerivedBimodule A A).mapIso (graphReverseTensorIso f) ≪≫
    (asIso ((MaoLuBimod.toDerivedBimodule A A).map (graphScalarMap f))).symm

theorem scalarUnitBimod_underlying (f : A ⟶ B) {C : DGAlgebra.Algebra R} (P : Bimod A C) :
    (scalarUnitBimodGeneric f P).hom=
      (extensionUnit f ((MaoLuBimod.forgetRightAction A C).obj P)).hom := by
  rw [scalarUnitBimodGeneric_hom,extensionUnit_hom]
  rfl

theorem scalarUnitBimod_quasiIso (f : A ⟶ B) (hf : QuasiIso f.hom)
    {C : DGAlgebra.Algebra R} (P : Bimod A C)
    (hP : IsKFlat ((MaoLuBimod.forgetRightAction A C).obj P)) :
    QuasiIso (scalarUnitBimodGeneric f P).hom := by
  rw [scalarUnitBimod_underlying]
  exact extensionUnit_flat_quasiIso f hf _ hP

end
end MaoLuQuasiIsoPicard

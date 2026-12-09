import MaoLuDerivedTensor.EnvelopingFlat
import MaoLuDerivedTensor.FieldProjective
import MaoLuDerivedTensor.OppositeComparison

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def envelopingFreeRightRestrictionHom (A B : DGAlgebra.Algebra R) :
    freeModule (MaoLuBimod.opposite B) A.X ⟶
      (restrictScalars (MaoLuBimod.envelopingRightMap A B)).obj
        (regularModule (MaoLuBimod.enveloping A B)) :=
  InternalModule.freeLift (MaoLuBimod.opposite B).X (MaoLuBimod.envelopingLeftMap A B).hom

theorem envelopingFreeRightRestrictionHom_hom (A B : DGAlgebra.Algebra R) :
    (envelopingFreeRightRestrictionHom A B).hom = MaoLuBimod.braidMap B.X A.X := by
  change B.X ◁ (MaoLuBimod.envelopingLeftMap A B).hom ≫
    ((MaoLuBimod.envelopingRightMap A B).hom ▷ (MaoLuBimod.enveloping A B).X ≫
      μ[(MaoLuBimod.enveloping A B).X]) = _
  rw [← Category.assoc,← tensorHom_def']
  exact MaoLuBimod.envelopingRightLeft_product A B

instance envelopingFreeRightRestrictionHom_isIso (A B : DGAlgebra.Algebra R) :
    IsIso (envelopingFreeRightRestrictionHom A B) := by
  haveI : IsIso ((forgetModule (MaoLuBimod.opposite B)).map (envelopingFreeRightRestrictionHom A B)) := by
    change IsIso (envelopingFreeRightRestrictionHom A B).hom
    rw [envelopingFreeRightRestrictionHom_hom]
    exact inferInstanceAs (IsIso (MaoLuBimod.braidIso B.X A.X).hom)
  exact isIso_of_reflects_iso _ (forgetModule (MaoLuBimod.opposite B))

def envelopingFreeRightRestrictionIso (A B : DGAlgebra.Algebra R) :
    freeModule (MaoLuBimod.opposite B) A.X ≅
      (restrictScalars (MaoLuBimod.envelopingRightMap A B)).obj
        (regularModule (MaoLuBimod.enveloping A B)) :=
  asIso (envelopingFreeRightRestrictionHom A B)

def envelopingRightModule {A B : DGAlgebra.Algebra R}
    (P : LeftModule (MaoLuBimod.enveloping A B)) : RightModule B :=
  MaoLuBimod.leftAsRight ((restrictScalars (MaoLuBimod.envelopingRightMap A B)).obj P)

variable {k : Type u} [Field k]

theorem enveloping_regular_rightRestriction_projective (A B : DGAlgebra.Algebra k) :
    IsKProjective ((restrictScalars (MaoLuBimod.envelopingRightMap A B)).obj
      (regularModule (MaoLuBimod.enveloping A B))) :=
  isKProjective_of_moduleIso (envelopingFreeRightRestrictionIso A B)
    (field_freeModule_projective (MaoLuBimod.opposite B) A.X)

theorem enveloping_projective_right_inverse_kFlat (A B : DGAlgebra.Algebra k)
    (P : LeftModule (MaoLuBimod.enveloping A B)) (hP : IsKProjective P) :
    IsRightKFlat ((rightModuleOppositeEquivalence B).inverse.obj
      ((restrictScalars (MaoLuBimod.envelopingRightMap A B)).obj P)) := by
  intro N hN
  letI (S : Type u) : PreservesColimitsOfShape (Discrete S)
      (relativeTensorOppositeDGFunctor N).toFunctor :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete S)
      ((rightModuleOppositeEquivalence B).inverse ⋙ (relativeTensorFunctor B).flip.obj N))
  exact dgFunctor_acyclic_of_projective
    (restrictionDGFunctor (MaoLuBimod.envelopingRightMap A B) (relativeTensorOppositeDGFunctor N))
    (isRightKFlat_inverse_of_projective _ (enveloping_regular_rightRestriction_projective A B) N hN) P hP

theorem enveloping_projective_right_kFlat (A B : DGAlgebra.Algebra k)
    (P : LeftModule (MaoLuBimod.enveloping A B)) (hP : IsKProjective P) :
    IsRightKFlat (envelopingRightModule P) := by
  intro N hN
  exact complexAcyclic_of_iso
    (((relativeTensorFunctor B).flip.obj N).mapIso
      (inverseRightComparison B ((restrictScalars (MaoLuBimod.envelopingRightMap A B)).obj P))).symm
    (enveloping_projective_right_inverse_kFlat A B P hP N hN)

end
end MaoLuDerivedTensor

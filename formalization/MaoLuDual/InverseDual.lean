import MaoLuDual.HomRightAction
import MaoLuBimod.DerivedEnvelopingEquivalence

namespace MaoLuDual
open CategoryTheory MonoidalCategory MaoLuBimod DGAlgebra
noncomputable section
universe u v
variable {R : Type u} [CommRing R]

/-- Hom from the chosen actual diagonal resolution to the regular enveloping bimodule. -/
def inverseDualModule (A : DGAlgebra.Algebra R) : RightModule (enveloping A A) :=
  homRightModule (Bimod.regular (enveloping A A)) (diagonalResolution A).source

@[simp] theorem inverseDualModule_X (A : DGAlgebra.Algebra R) :
    (inverseDualModule A).X=moduleHomComplex (diagonalResolution A).source (regularModule (enveloping A A)) := rfl

def inverseDualRightDerived (A : DGAlgebra.Algebra R) : DerivedRightModule (enveloping A A) :=
  (toDerivedBimodule (baseAlgebra R) (enveloping A A)).obj (inverseDualModule A)

variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def rightUnderlyingToDerived (B : DGAlgebra.Algebra R) : RightModule B ⥤ DerivedCategory (ModuleCat R) :=
  forgetRightModule B ⋙ DerivedCategory.Q

theorem rightUnderlying_inverts (B : DGAlgebra.Algebra R) :
    (bimoduleQuasiIsomorphisms (baseAlgebra R) B).IsInvertedBy (rightUnderlyingToDerived B) := by
  intro M N f hf
  letI : QuasiIso f.hom := hf
  change IsIso (DerivedCategory.Q.map f.hom)
  infer_instance

def derivedRightUnderlying (B : DGAlgebra.Algebra R) : DerivedRightModule B ⥤ DerivedCategory (ModuleCat R) :=
  Localization.lift _ (rightUnderlying_inverts B) (toDerivedBimodule (baseAlgebra R) B)

def derivedRightUnderlyingFactors (B : DGAlgebra.Algebra R) :
    toDerivedBimodule (baseAlgebra R) B ⋙ derivedRightUnderlying B ≅ rightUnderlyingToDerived B :=
  Localization.fac _ (rightUnderlying_inverts B) (toDerivedBimodule (baseAlgebra R) B)

/-- The genuine right module dual agrees with the resolution-derived base-valued RHom. -/
def inverseDualUnderlyingIso (A : DGAlgebra.Algebra R) :
    (derivedRightUnderlying (enveloping A A)).obj (inverseDualRightDerived A) ≅ diagonalDualBase A :=
  (derivedRightUnderlyingFactors (enveloping A A)).app (inverseDualModule A) ≪≫
    ((diagonalRHomFactors A).app (regularModule (enveloping A A))).symm

end
end MaoLuDual

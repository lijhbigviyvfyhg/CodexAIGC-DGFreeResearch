import MaoLuDerivedTensor.FieldFreeFlat
import MaoLuDerivedTensor.RestrictionFlat
import MaoLuBimod.EnvelopingProducts

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def envelopingFreeRestrictionHom (A B : DGAlgebra.Algebra R) :
    freeModule A B.X ⟶
      (restrictScalars (MaoLuBimod.envelopingLeftMap A B)).obj
        (regularModule (MaoLuBimod.enveloping A B)) :=
  InternalModule.freeLift A.X (MaoLuBimod.envelopingRightMap A B).hom

theorem envelopingFreeRestrictionHom_hom (A B : DGAlgebra.Algebra R) :
    (envelopingFreeRestrictionHom A B).hom = 𝟙 (A.X ⊗ B.X) := by
  change A.X ◁ (MaoLuBimod.envelopingRightMap A B).hom ≫
    ((MaoLuBimod.envelopingLeftMap A B).hom ▷ (MaoLuBimod.enveloping A B).X ≫
      μ[(MaoLuBimod.enveloping A B).X]) = _
  rw [← Category.assoc,← tensorHom_def']
  exact MaoLuBimod.envelopingLeftRight_product A B

instance envelopingFreeRestrictionHom_isIso (A B : DGAlgebra.Algebra R) :
    IsIso (envelopingFreeRestrictionHom A B) := by
  haveI : IsIso ((forgetModule A).map (envelopingFreeRestrictionHom A B)) := by
    change IsIso (envelopingFreeRestrictionHom A B).hom
    rw [envelopingFreeRestrictionHom_hom]
    exact IsIso.id _
  exact isIso_of_reflects_iso _ (forgetModule A)

def envelopingFreeRestrictionIso (A B : DGAlgebra.Algebra R) :
    freeModule A B.X ≅
      (restrictScalars (MaoLuBimod.envelopingLeftMap A B)).obj
        (regularModule (MaoLuBimod.enveloping A B)) :=
  asIso (envelopingFreeRestrictionHom A B)

variable {k : Type u} [Field k]

theorem enveloping_regular_left_kFlat (A B : DGAlgebra.Algebra k) :
    IsKFlat ((restrictScalars (MaoLuBimod.envelopingLeftMap A B)).obj
      (regularModule (MaoLuBimod.enveloping A B))) :=
  isKFlat_of_moduleIso (envelopingFreeRestrictionIso A B) (field_freeModule_kFlat A B.X)

theorem enveloping_projective_left_kFlat (A B : DGAlgebra.Algebra k)
    (P : LeftModule (MaoLuBimod.enveloping A B)) (hP : IsKProjective P) :
    IsKFlat ((restrictScalars (MaoLuBimod.envelopingLeftMap A B)).obj P) :=
  isKFlat_restriction_of_regular (MaoLuBimod.envelopingLeftMap A B)
    (enveloping_regular_left_kFlat A B) P hP

end
end MaoLuDerivedTensor

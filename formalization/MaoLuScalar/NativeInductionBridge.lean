import MaoLuScalar.DerivedCounit
import MaoLuScalarSupport

namespace MaoLuScalar
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem extension_native (f : A ⟶ B) : extendScalars f=inductionModuleFunctor f := rfl

def scalarAdjunction (f : A ⟶ B) : extendScalars f ⊣ restrictScalars f := by
  rw [extension_native]
  exact inductionModuleAdjunction f

theorem extensionUnit_native (f : A ⟶ B) (M : LeftModule A) :
    extensionUnit f M=(inductionModuleAdjunction f).unit.app M := by
  apply Mod_.hom_ext
  rw [extensionUnit_hom,inductionModuleUnit_hom]
  change (λ_ M.X).inv ≫ (η[B.X] ▷ M.X) ≫ extensionπ f M=
    ((λ_ M.X).inv ≫ (η[B.X] ▷ M.X)) ≫ extensionπ f M
  exact (Category.assoc _ _ _).symm

theorem extensionCounit_native (f : A ⟶ B) (N : LeftModule B) :
    extensionCounit f N=(inductionModuleAdjunction f).counit.app N := by
  apply Mod_.hom_ext
  apply CategoryTheory.Limits.coequalizer.hom_ext
  change extensionπ f ((restrictScalars f).obj N) ≫ extensionCounitHom f N=
    inductionModuleπ f ((restrictScalars f).obj N) ≫ ((inductionModuleAdjunction f).counit.app N).hom
  rw [extensionπ_counit,inductionModuleπ_counit]

theorem extension_projective (f : A ⟶ B) (P : LeftModule A) (hP : IsKProjective P) :
    IsKProjective (extendObj f P) := isKProjective_inductionModule f P hP

def quasiIsoRestrictionFunctorIso (f : A ⟶ B) (hf : QuasiIso f.hom) :
    (quasiIsoStrictDerivedEquivalence f hf).functor ≅ derivedRestrictScalars f :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (derivedRestrictScalars f) (derivedEquivalence A).unitIso.symm ≪≫
    Functor.rightUnitor _

theorem derivedRestriction_isEquivalence (f : A ⟶ B) (hf : QuasiIso f.hom) :
    (derivedRestrictScalars f).IsEquivalence :=
  Functor.isEquivalence_of_iso (quasiIsoRestrictionFunctorIso f hf)

theorem derivedRestriction_isTriangulated (f : A ⟶ B) :
    (derivedRestrictScalars f).IsTriangulated := inferInstance

theorem derivedRestriction_linear (f : A ⟶ B) :
    (derivedRestrictScalars f).Linear R := inferInstance

end
end MaoLuScalar

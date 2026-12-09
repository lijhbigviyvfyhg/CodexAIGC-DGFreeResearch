import MaoLuConstantModules.ForgetComparison
import Mathlib.Algebra.Homology.DerivedCategory.Basic

namespace MaoLuConstantModules
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem inverse_quasiIso {K L : CochainComplex (ModuleCat S) ℤ} (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIso (((constantModuleEquivalence (R := R) (S := S)).inverse.map f).hom) := by
  apply (toOrdinary_quasiIso_iff _).1
  let E := constantModuleEquivalence (R := R) (S := S)
  have he : Arrow.mk ((toOrdinary (R := R) (S := S)).map (E.inverse.map f)) ≅ Arrow.mk f :=
    Arrow.isoMk (E.counitIso.app K) (E.counitIso.app L) (by simpa only [Functor.comp_map,Functor.id_map,Iso.app_hom]
      using (E.counitIso.hom.naturality f).symm)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ he).2 hf

def ordinaryDerivedInput : LeftModule (constantAlgebra (R := R) S) ⥤ DerivedCategory (ModuleCat S) :=
  toOrdinary ⋙ DerivedCategory.Q

theorem ordinaryDerivedInput_inverts : (quasiIsomorphisms (constantAlgebra (R := R) S)).IsInvertedBy
    (ordinaryDerivedInput (R := R) (S := S)) := by
  intro M N f hf
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat S) _).2 ((toOrdinary_quasiIso_iff f).2 hf)

instance ordinaryDerivedInput_isLocalization :
    (ordinaryDerivedInput (R := R) (S := S)).IsLocalization (quasiIsomorphisms (constantAlgebra S)) := by
  let E := constantModuleEquivalence (R := R) (S := S)
  refine Functor.IsLocalization.of_equivalence_source
    (DerivedCategory.Q (C := ModuleCat S)) (HomologicalComplex.quasiIso (ModuleCat S) (ComplexShape.up ℤ))
    (ordinaryDerivedInput (R := R) (S := S)) (quasiIsomorphisms (constantAlgebra S)) E.symm ?_
    ordinaryDerivedInput_inverts ?_
  · intro K L f hf
    exact (quasiIsomorphisms (constantAlgebra (R := R) S)).le_isoClosure _ (inverse_quasiIso f hf)
  · exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
      Functor.leftUnitor _

def ordinaryDerivedEquivalence :
    DGAlgebra.Derived (constantAlgebra (R := R) S) ≌ DerivedCategory (ModuleCat S) :=
  Localization.uniq (toDerived (constantAlgebra S)) ordinaryDerivedInput
    (quasiIsomorphisms (constantAlgebra S))

def ordinaryDerivedEquivalenceFactors : toDerived (constantAlgebra (R := R) S) ⋙
    (ordinaryDerivedEquivalence (R := R) (S := S)).functor ≅ ordinaryDerivedInput :=
  Localization.compUniqFunctor _ _ _

end
end MaoLuConstantModules

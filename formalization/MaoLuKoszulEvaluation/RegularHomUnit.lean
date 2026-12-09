import MaoLuKoszulEvaluation.FullHomKernels

namespace MaoLuKoszulEvaluation
open CategoryTheory MonoidalCategory HomologicalComplex CategoryTheory.Limits DGAlgebra
open MaoLuBimod MaoLuDual MaoLuKoszulGenerators
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def moduleRegularTensorIso (P : Bimod B A) :
    (bimoduleTensorModuleFunctor P).obj (regularModule A) ≅ InternalBimodule.toLeftModule P :=
  (forgetRightAction B A).mapIso (Bimod.rightUnitorBimod P)

def regularTensorTranspose (P : Bimod B A) :
    regularModule A ⟶ (bimoduleHomModuleFunctor P).obj (InternalBimodule.toLeftModule P) :=
  (bimoduleTensorHomEquiv P _ _) (moduleRegularTensorIso P).hom

theorem regularTensorTranspose_hom (P : Bimod B A) :
    (regularTensorTranspose P).hom = bimoduleRightActionCurry P := by
  change moduleTensorCurry (bimoduleTensorProjection P (regularModule A) ≫
    (moduleRegularTensorIso P).hom) = moduleTensorCurry (InternalBimodule.rightActionHom P)
  congr 1
  apply Mod_.hom_ext
  change coequalizer.π _ _ ≫ coequalizer.desc P.actRight _ = P.actRight
  exact coequalizer.π_desc _ _

/-- These maps have different module actions on source and target. This is an
equality of their underlying complex maps, with the homogeneous signs checked. -/
theorem rightActionCurry_eq_accepted (P : Bimod B A) :
    bimoduleRightActionCurry P = (rightActionUnit P).hom := by
  apply HomologicalComplex.Hom.ext
  funext r
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  change (bimoduleRightActionCurry P).f r b = (rightActionUnit P).hom.f r b
  rw [rightActionUnit_value]
  apply Subtype.ext
  apply Cochain.ext
  intro j q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change (((bimoduleRightActionEndHom P).hom.f r b).val.v j q h p) =
    (rightOperator P r b).v j q h p
  rw [bimoduleRightActionEndHom_v, rightOperator_v, opLeftElem]
  rfl

theorem regularTensorTranspose_quasiIso (P : Bimod B A)
    (hP : IsQuasiIso (rightActionUnit P)) : IsQuasiIso (regularTensorTranspose P) := by
  change QuasiIso (regularTensorTranspose P).hom
  rw [regularTensorTranspose_hom, rightActionCurry_eq_accepted]
  exact hP

theorem strictRegularHomUnit_quasiIso (P : Bimod B A)
    (hP : IsQuasiIso (rightActionUnit P)) :
    IsQuasiIso ((bimoduleTensorHomAdjunction P).unit.app (regularModule A)) := by
  have he : regularTensorTranspose P =
      (bimoduleTensorHomAdjunction P).unit.app (regularModule A) ≫
        (bimoduleHomModuleFunctor P).map (moduleRegularTensorIso P).hom := by
    calc
      regularTensorTranspose P = (bimoduleTensorHomAdjunction P).homEquiv _ _
          (moduleRegularTensorIso P).hom := by
        rw [bimoduleTensorHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
        rfl
      _ = _ := by rw [Adjunction.homEquiv_unit]
  apply (toDerived_map_isIso_iff A _).1
  letI : IsIso ((toDerived A).map (regularTensorTranspose P)) :=
    (toDerived_map_isIso_iff A _).2 (regularTensorTranspose_quasiIso P hP)
  exact IsIso.of_isIso_fac_right (by rw [← Functor.map_comp, ← he])

end
end MaoLuKoszulEvaluation

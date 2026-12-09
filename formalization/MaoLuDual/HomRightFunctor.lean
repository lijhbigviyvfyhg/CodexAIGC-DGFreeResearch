import MaoLuDual.HomRightAction

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex MaoLuBimod DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homOpGradedAction_tmul (M : Bimod A B) (P : LeftModule A)
    (i j q : ℤ) (h : i+j=q) (b : B.X.X i) (z : aLinearCochains P (leftUnderlying M) j) :
    (actionMap (homOpGradedAction M P).toModule).f q
      (tmul B.X (moduleHomComplex P (leftUnderlying M)) i j q h b z) =
      moduleCochainComp z (rightModuleOperator M i b) (by omega) := by
  change (ιTensorObj B.X (moduleHomComplex P (leftUnderlying M)) i j q h ≫
    (homOpGradedAction M P).action.f q) (b ⊗ₜ[R] z) = _
  have he := GradedAction.ι_action_f (homOpGradedAction M P) i j q h
  exact (congrArg (fun t : B.X.X i ⊗ (moduleHomComplex P (leftUnderlying M)).X j ⟶
      (moduleHomComplex P (leftUnderlying M)).X q => t (b ⊗ₜ[R] z)) he).trans
    (homOpAction_apply M P i j q h b z)

/-- Precomposition retains the full opposite-algebra action on the Hom complex. -/
def homOpPrecomp (M : Bimod A B) {P P' : LeftModule A} (f : P' ⟶ P) :
    (homOpGradedAction M P).toModule ⟶ (homOpGradedAction M P').toModule :=
  Mod_.Hom.mk' (moduleHomPrecomp f (leftUnderlying M)) (by
    apply tensor_hom_ext
    intro i j q h b z
    change (moduleHomPrecomp f (leftUnderlying M)).f q
        ((actionMap (homOpGradedAction M P).toModule).f q
          (tmul B.X (moduleHomComplex P (leftUnderlying M)) i j q h b z)) =
      (actionMap (homOpGradedAction M P').toModule).f q
        ((B.X ◁ moduleHomPrecomp f (leftUnderlying M)).f q
          (tmul B.X (moduleHomComplex P (leftUnderlying M)) i j q h b z))
    rw [homOpGradedAction_tmul,tmul_whiskerLeft,homOpGradedAction_tmul]
    change moduleCochainComp (k:=q) (strictMapToModuleCocycle f).val
        (moduleCochainComp (k:=q) z (rightModuleOperator M i b) (by omega)) (by omega) =
      moduleCochainComp (k:=q)
        (moduleCochainComp (k:=j) (strictMapToModuleCocycle f).val z (by omega))
        (rightModuleOperator M i b) (by omega)
    exact (moduleCochainComp_assoc _ _ _ (by omega) (by omega) (by omega)).symm)

def homRightPrecomp (M : Bimod A B) {P P' : LeftModule A} (f : P' ⟶ P) :
    homRightModule M P ⟶ homRightModule M P' :=
  (leftAsRightFunctor B).map (homOpPrecomp M f)

@[simp] theorem homRightPrecomp_hom (M : Bimod A B) {P P' : LeftModule A} (f : P' ⟶ P) :
    (homRightPrecomp M f).hom=moduleHomPrecomp f (leftUnderlying M) := rfl

@[simp] theorem homRightPrecomp_id (M : Bimod A B) (P : LeftModule A) :
    homRightPrecomp M (𝟙 P)=𝟙 (homRightModule M P) := by
  apply Bimod.hom_ext
  exact moduleHomPrecomp_id P (leftUnderlying M)

theorem homRightPrecomp_comp (M : Bimod A B) {P P' P'' : LeftModule A}
    (f : P' ⟶ P) (g : P'' ⟶ P') :
    homRightPrecomp M (g ≫ f)=homRightPrecomp M f ≫ homRightPrecomp M g := by
  apply Bimod.hom_ext
  exact moduleHomPrecomp_comp f g (leftUnderlying M)

def homRightContravariant (M : Bimod A B) : (LeftModule A)ᵒᵖ ⥤ RightModule B where
  obj P := homRightModule M P.unop
  map f := homRightPrecomp M f.unop
  map_id P := homRightPrecomp_id M P.unop
  map_comp f g := homRightPrecomp_comp M f.unop g.unop

end
end MaoLuDual

import MaoLuBimod.DerivedBimodule
import DGAlgebra.ModuleCochainComponents

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex MaoLuBimod
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

abbrev leftUnderlying (M : Bimod A B) := (forgetRightAction A B).obj M

/-- Signed right multiplication, regarded as a homogeneous operator on the left DG module. -/
def rightOperator (M : Bimod A B) (n : ℤ) (b : B.X.X n) :
    Cochain (leftUnderlying M).X (leftUnderlying M).X n :=
  DGAlgebra.actionCochain (rightAsLeft M) n b

theorem rightOperator_v (M : Bimod A B) (n p q : ℤ) (h : p+n=q)
    (b : B.X.X n) (m : M.X.X p) :
    (rightOperator M n b).v p q h m=leftElem (opLeftBimod M) n p q (by omega) b m := rfl

theorem rightOperator_aLinear (M : Bimod A B) (n : ℤ) (b : B.X.X n) :
    DGAlgebra.IsALinear (M:=leftUnderlying M) (N:=leftUnderlying M) (rightOperator M n b) := by
  apply (DGAlgebra.isALinear_iff_components _).2
  intro i j q h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a m
  have hc := opLeft_commute M n i j (i+j) (j+n) q rfl (by omega) (by omega) b a m
  simpa only [rightOperator,DGAlgebra.actionCochain,Cochain.mk_v,DGAlgebra.homogeneousAction,
    TensorProduct.curry_apply,DGAlgebra.actionComponent,ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,leftElem,opLeftBimod,
    DGAlgebra.InternalModule.toBimodObj,leftUnderlying,forgetRightAction,rightAsLeft] using hc

def rightModuleOperator (M : Bimod A B) (n : ℤ) (b : B.X.X n) :
    DGAlgebra.aLinearCochains (leftUnderlying M) (leftUnderlying M) n :=
  ⟨rightOperator M n b,rightOperator_aLinear M n b⟩

theorem rightModuleOperator_d (M : Bimod A B) (n : ℤ) (b : B.X.X n) :
    DGAlgebra.moduleHomDifferential (leftUnderlying M) (leftUnderlying M) n (n+1) (rightModuleOperator M n b)=
      rightModuleOperator M (n+1) (B.X.d n (n+1) b) := by
  apply Subtype.ext
  exact DGAlgebra.actionCochain_δ (rightAsLeft M) n b

theorem rightModuleOperator_add (M : Bimod A B) (n : ℤ) (b c : B.X.X n) :
    rightModuleOperator M n (b+c)=rightModuleOperator M n b+rightModuleOperator M n c := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change DGAlgebra.homogeneousAction (rightAsLeft M) n p q (by omega) (b+c) m=
    DGAlgebra.homogeneousAction (rightAsLeft M) n p q (by omega) b m+
      DGAlgebra.homogeneousAction (rightAsLeft M) n p q (by omega) c m
  simp only [map_add,LinearMap.add_apply]

theorem rightModuleOperator_smul (M : Bimod A B) (n : ℤ) (r : R) (b : B.X.X n) :
    rightModuleOperator M n (r • b)=r • rightModuleOperator M n b := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change DGAlgebra.homogeneousAction (rightAsLeft M) n p q (by omega) (r • b) m=
    r • DGAlgebra.homogeneousAction (rightAsLeft M) n p q (by omega) b m
  simp only [map_smul,LinearMap.smul_apply]

theorem rightModuleOperator_mul (M : Bimod A B) (i j q : ℤ) (h : i+j=q)
    (b : B.X.X i) (c : B.X.X j) :
    DGAlgebra.moduleCochainComp (rightModuleOperator M j c) (rightModuleOperator M i b) (by omega)=
      rightModuleOperator M q (mulElem (opposite B) i j q h b c) := by
  apply Subtype.ext
  change (rightOperator M j c).comp (rightOperator M i b) (by omega)=
    rightOperator M q (mulElem (opposite B) i j q h b c)
  apply Cochain.ext
  intro p s hs
  rw [Cochain.comp_v _ _ (show j+i=q by omega) p (p+j) s rfl (by omega)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change (rightOperator M i b).v (p+j) s (by omega) ((rightOperator M j c).v p (p+j) rfl m)=_
  rw [rightOperator_v,rightOperator_v,rightOperator_v]
  exact (leftElem_assoc' (opLeftBimod M) i j p q (p+j) s h (by omega) (by omega) b c m).symm

def homIdentity (M : DGAlgebra.LeftModule A) : DGAlgebra.aLinearCochains M M 0 :=
  ⟨Cochain.ofHom (𝟙 M.X),DGAlgebra.isALinear_strictMap (𝟙 M)⟩

theorem rightModuleOperator_unit (M : Bimod A B) :
    rightModuleOperator M 0 (DGAlgebra.algebraUnitComponent (opposite B) 1)=homIdentity (leftUnderlying M) := by
  apply Subtype.ext
  apply Cochain.ext₀
  intro p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  have hu := congrArg (fun f : M.X.X p ⟶ M.X.X p => f m)
    (DGAlgebra.actionComponent_unit (opposite B) (rightAsLeft M) p)
  simpa only [rightModuleOperator,rightOperator,DGAlgebra.actionCochain,Cochain.mk_v,
    DGAlgebra.homogeneousAction,TensorProduct.curry_apply,ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,ModuleCat.MonoidalCategory.whiskerRight_apply,
    homIdentity,Cochain.ofHom_v,HomologicalComplex.id_f,ModuleCat.id_apply] using hu

end
end MaoLuDual

import DGAlgebra.GradedAction
import DGAlgebra.ModuleFreeGraded

/-! Coproducts of arbitrary DG modules, computed on the underlying complexes. -/

universe u
open CategoryTheory HomologicalComplex MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {S : Type u}

def complexCoproductComponentIsColimit (K : S → Complex.{u,u} R) (i : ℤ) :
    IsColimit (Cofan.mk ((∐ K).X i) (fun s => (Sigma.ι K s).f i)) :=
  isColimitOfHasCoproductOfPreservesColimit
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i) K

def complexCoproductTensorLeftIsColimit (X : ModuleCat.{u} R)
    (K : S → Complex.{u,u} R) (i : ℤ) :
    IsColimit (Cofan.mk (X ⊗ (∐ K).X i) (fun s => X ◁ (Sigma.ι K s).f i)) :=
  isColimitCofanMkObjOfIsColimit (tensorLeft X) (fun s => (K s).X i) _
    (complexCoproductComponentIsColimit K i)

def complexCoproductTensorLeftDesc (X : ModuleCat.{u} R) (K : S → Complex.{u,u} R)
    (i : ℤ) {Y : ModuleCat.{u} R} (f : ∀ s, X ⊗ (K s).X i ⟶ Y) :
    X ⊗ (∐ K).X i ⟶ Y :=
  (complexCoproductTensorLeftIsColimit X K i).desc (Cofan.mk Y f)

@[reassoc]
theorem complexCoproductTensorLeft_ι_desc (X : ModuleCat.{u} R)
    (K : S → Complex.{u,u} R) (i : ℤ) {Y : ModuleCat.{u} R}
    (f : ∀ s, X ⊗ (K s).X i ⟶ Y) (s : S) :
    X ◁ (Sigma.ι K s).f i ≫ complexCoproductTensorLeftDesc X K i f = f s :=
  Cofan.IsColimit.inj_desc _ (complexCoproductTensorLeftIsColimit X K i) s

theorem complexCoproductTensorLeft_hom_ext (X : ModuleCat.{u} R)
    (K : S → Complex.{u,u} R) (i : ℤ) {Y : ModuleCat.{u} R}
    {f g : X ⊗ (∐ K).X i ⟶ Y}
    (h : ∀ s, X ◁ (Sigma.ι K s).f i ≫ f = X ◁ (Sigma.ι K s).f i ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (complexCoproductTensorLeftIsColimit X K i) _ _ h

variable {A : Algebra R} (M : S → LeftModule A)

def moduleCoproductComponent (i j q : ℤ) (h : i + j = q) :
    A.X.X i ⊗ (∐ fun s => (M s).X).X j ⟶ (∐ fun s => (M s).X).X q :=
  complexCoproductTensorLeftDesc (A.X.X i) (fun s => (M s).X) j
    (fun s => actionComponent (M s) i j q h ≫ (Sigma.ι (fun s => (M s).X) s).f q)

@[reassoc]
theorem moduleCoproduct_ι_component (i j q : ℤ) (h : i + j = q) (s : S) :
    A.X.X i ◁ (Sigma.ι (fun s => (M s).X) s).f j ≫ moduleCoproductComponent M i j q h =
      actionComponent (M s) i j q h ≫ (Sigma.ι (fun s => (M s).X) s).f q :=
  complexCoproductTensorLeft_ι_desc _ _ _ _ s

def moduleCoproductGradedAction : GradedAction A (∐ fun s => (M s).X) where
  component := moduleCoproductComponent M
  comm_d := by
    intro i j q h
    apply complexCoproductTensorLeft_hom_ext
    intro s
    simp only [Preadditive.comp_add, Linear.comp_units_smul]
    rw [moduleCoproduct_ι_component_assoc, (Sigma.ι (fun s => (M s).X) s).comm,
      ← Category.assoc, actionComponent_comm_d (M s) i j q h]
    simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc]
    rw [whisker_exchange_assoc, moduleCoproduct_ι_component]
    rw [← whiskerLeft_comp_assoc, (Sigma.ι (fun s => (M s).X) s).comm,
      whiskerLeft_comp_assoc, moduleCoproduct_ι_component]
  unit_smul := by
    intro j
    apply Cofan.IsColimit.hom_ext (complexCoproductComponentIsColimit (fun s => (M s).X) j)
    intro s
    change (Sigma.ι (fun s => (M s).X) s).f j ≫
      (λ_ ((∐ fun s => (M s).X).X j)).inv ≫
      (algebraUnitComponent A ▷ (∐ fun s => (M s).X).X j) ≫
      moduleCoproductComponent M 0 j j (zero_add j) = _
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      moduleCoproduct_ι_component]
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
      congrArg (fun f => f ≫ (Sigma.ι (fun s => (M s).X) s).f j)
        (actionComponent_unit A (M s) j)
  mul_smul := by
    intro i j k q h
    apply complexCoproductTensorLeft_hom_ext
    intro s
    change (A.X.X i ⊗ A.X.X j) ◁ (Sigma.ι (fun s => (M s).X) s).f k ≫
      (actionComponent (regularModule A) i j (i + j) rfl ▷
        (∐ fun s => (M s).X).X k) ≫ moduleCoproductComponent M (i + j) k q h = _
    rw [whisker_exchange_assoc]
    change (actionComponent (regularModule A) i j (i + j) rfl ▷ (M s).X.X k) ≫
      A.X.X (i + j) ◁ (Sigma.ι (fun s => (M s).X) s).f k ≫
        moduleCoproductComponent M (i + j) k q h = _
    rw [moduleCoproduct_ι_component, ← Category.assoc,
      actionComponent_assoc A (M s) i j k q h]
    simp only [Category.assoc]
    change _ = (A.X.X i ⊗ A.X.X j) ◁ (Sigma.ι (fun s => (M s).X) s).f k ≫
      (α_ (A.X.X i) (A.X.X j) ((∐ fun s => (M s).X).X k)).hom ≫
      A.X.X i ◁ moduleCoproductComponent M j k (j + k) rfl ≫
      moduleCoproductComponent M i (j + k) q (by omega)
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      moduleCoproduct_ι_component, whiskerLeft_comp_assoc,
      moduleCoproduct_ι_component]

def moduleCoproduct : LeftModule A := (moduleCoproductGradedAction M).toModule

def moduleCoproductι (s : S) : M s ⟶ moduleCoproduct M :=
  Mod_.Hom.mk' (Sigma.ι (fun s => (M s).X) s) (by
    letI : Mod_Class A.X (∐ fun s => (M s).X) := (moduleCoproduct M).mod
    have hmod : IsMod_Hom A.X (Sigma.ι (fun s => (M s).X) s) := by
      apply (isModHom_iff_actionComponent (M := M s) (N := moduleCoproduct M) _).2
      intro i j q h
      change actionComponent (M s) i j q h ≫ (Sigma.ι (fun s => (M s).X) s).f q =
        A.X.X i ◁ (Sigma.ι (fun s => (M s).X) s).f j ≫
          actionComponent (moduleCoproductGradedAction M).toModule i j q h
      rw [GradedAction.actionComponent_toModule]
      exact (moduleCoproduct_ι_component M i j q h s).symm
    exact hmod.smul_hom)

@[reassoc]
theorem complexCoproduct_ι_desc_f (K : S → Complex.{u,u} R) {N : Complex.{u,u} R}
    (f : ∀ s, K s ⟶ N) (s : S) (i : ℤ) :
    (Sigma.ι K s).f i ≫ (Sigma.desc f).f i = (f s).f i :=
  congrArg (fun g : K s ⟶ N => g.f i) (Sigma.ι_desc f s)

def moduleCoproductDesc {N : LeftModule A} (f : ∀ s, M s ⟶ N) : moduleCoproduct M ⟶ N :=
  Mod_.Hom.mk' (Sigma.desc (fun s => (f s).hom)) (by
    letI : Mod_Class A.X (∐ fun s => (M s).X) := (moduleCoproduct M).mod
    have hmod : IsMod_Hom A.X (Sigma.desc (fun s => (f s).hom)) := by
      apply (isModHom_iff_actionComponent (M := moduleCoproduct M) (N := N) _).2
      intro i j q h
      change actionComponent (moduleCoproductGradedAction M).toModule i j q h ≫
        (Sigma.desc (fun s => (f s).hom)).f q = _
      rw [GradedAction.actionComponent_toModule]
      change moduleCoproductComponent M i j q h ≫
        (Sigma.desc (fun s => (f s).hom)).f q =
          A.X.X i ◁ (Sigma.desc (fun s => (f s).hom)).f j ≫ actionComponent N i j q h
      apply complexCoproductTensorLeft_hom_ext
      intro s
      rw [← Category.assoc, moduleCoproduct_ι_component]
      simp only [Category.assoc]
      rw [complexCoproduct_ι_desc_f, ← whiskerLeft_comp_assoc,
        complexCoproduct_ι_desc_f]
      exact (isModHom_iff_actionComponent (f s).hom).1 inferInstance i j q h
    exact hmod.smul_hom)

@[simp, reassoc]
theorem moduleCoproductι_desc {N : LeftModule A} (f : ∀ s, M s ⟶ N) (s : S) :
    moduleCoproductι M s ≫ moduleCoproductDesc M f = f s := by
  apply Mod_.hom_ext
  exact Sigma.ι_desc (fun s => (f s).hom) s

def moduleCoproductCofan : Cofan M := Cofan.mk (moduleCoproduct M) (moduleCoproductι M)

def moduleCoproductIsColimit : IsColimit (moduleCoproductCofan M) := by
  refine mkCofanColimit (moduleCoproductCofan M)
    (fun t => moduleCoproductDesc M t.inj) ?_ ?_
  · intro t s
    exact moduleCoproductι_desc M t.inj s
  · intro t m hm
    apply Mod_.hom_ext
    apply Cofan.IsColimit.hom_ext (coproductIsCoproduct (fun s => (M s).X))
    intro s
    change (Sigma.ι (fun s => (M s).X) s) ≫ m.hom =
      (Sigma.ι (fun s => (M s).X) s) ≫ (Sigma.desc (fun s => (t.inj s).hom))
    rw [Sigma.ι_desc]
    exact congrArg Mod_.Hom.hom (hm s)

instance leftModule_hasCoproduct : HasCoproduct M :=
  ⟨⟨moduleCoproductCofan M, moduleCoproductIsColimit M⟩⟩

instance leftModule_hasCoproducts : HasCoproducts.{u} (LeftModule A) :=
  hasCoproducts_of_colimit_cofans moduleCoproductCofan moduleCoproductIsColimit

instance forgetModule_preservesCoproduct :
    PreservesColimit (Discrete.functor M) (forgetModule A) :=
  preservesColimit_of_preserves_colimit_cocone (moduleCoproductIsColimit M)
    ((isColimitMapCoconeCofanMkEquiv (forgetModule A) M (moduleCoproductι M)).symm
      (coproductIsCoproduct (fun s => (M s).X)))

instance forgetModule_preservesCoproductsOfShape :
    PreservesColimitsOfShape (Discrete S) (forgetModule A) where
  preservesColimit := fun {F} =>
    preservesColimit_of_iso_diagram (forgetModule A) (Discrete.natIsoFunctor (F := F)).symm

end DGAlgebra

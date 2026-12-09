import DGAlgebra.ModuleTensorHom

/-! A componentwise constructor for genuine DG module structures. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mon_Class Mod_Class

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R]

def algebraUnitComponent (A : Algebra R) : 𝟙_ (ModuleCat.{u} R) ⟶ A.X.X 0 :=
  (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ≫
    (Mon_Class.one (X := A.X)).f 0

/-- Graded action maps with the unit, associativity and Leibniz identities.
The constructor below proves that these data give an actual internal DG module. -/
structure GradedAction (A : Algebra R) (K : Complex.{u, u} R) where
  component (i j q : ℤ) (h : i + j = q) : A.X.X i ⊗ K.X j ⟶ K.X q
  comm_d (i j q : ℤ) (h : i + j + 1 = q) :
    component i j (i + j) rfl ≫ K.d (i + j) q =
      (A.X.d i (i + 1) ▷ K.X j) ≫ component (i + 1) j q (by omega) +
        i.negOnePow • ((A.X.X i ◁ K.d j (j + 1)) ≫ component i (j + 1) q (by omega))
  unit_smul (j : ℤ) :
    (λ_ (K.X j)).inv ≫ (algebraUnitComponent A ▷ K.X j) ≫
      component 0 j j (zero_add j) = 𝟙 _
  mul_smul (i j k q : ℤ) (h : i + j + k = q) :
    (actionComponent (regularModule A) i j (i + j) rfl ▷ K.X k) ≫
        component (i + j) k q h =
      (α_ (A.X.X i) (A.X.X j) (K.X k)).hom ≫
        (A.X.X i ◁ component j k (j + k) rfl) ≫ component i (j + k) q (by omega)

namespace GradedAction

variable {A : Algebra R} {K : Complex.{u, u} R} (ρ : GradedAction A K)

def action : A.X ⊗ K ⟶ K where
  f q := mapBifunctorDesc (K₁ := A.X) (K₂ := K) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ) (fun i j h => ρ.component i j q h)
  comm' p q hpq := by
    change p + 1 = q at hpq
    apply mapBifunctor.hom_ext (K₁ := A.X) (K₂ := K)
      (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
    intro i j hij
    change i + j = p at hij
    subst p
    change ιTensorObj A.X K i j (i + j) rfl ≫
      (mapBifunctorDesc (fun i' j' h => ρ.component i' j' (i + j) h) ≫ K.d (i + j) q) = _
    rw [← Category.assoc, ι_mapBifunctorDesc, ρ.comm_d i j q hpq]
    change _ = ιTensorObj A.X K i j (i + j) rfl ≫
      ((A.X ⊗ K).d (i + j) q ≫ mapBifunctorDesc (fun i j h => ρ.component i j q h))
    rw [← Category.assoc, ιTensorObj_d A.X K i j (i + j) q rfl hpq,
      Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
      ι_mapBifunctorDesc, Category.assoc, ι_mapBifunctorDesc]

@[reassoc]
theorem ι_action_f (i j q : ℤ) (h : i + j = q) :
    ιTensorObj A.X K i j q h ≫ ρ.action.f q = ρ.component i j q h := by
  change ιMapBifunctor A.X K (curriedTensor (ModuleCat R)) (ComplexShape.up ℤ) i j q h ≫
    mapBifunctorDesc (fun i j h => ρ.component i j q h) = _
  exact ι_mapBifunctorDesc _ i j h

end GradedAction

@[reassoc]
theorem tensorRight_component_map {K L : Complex.{u, u} R} (f : K ⟶ L)
    (S : Complex.{u, u} R) (i j q : ℤ) (h : i + j = q) :
    ιTensorObj K S i j q h ≫ (f ▷ S).f q =
      (f.f i ▷ S.X j) ≫ ιTensorObj L S i j q h := by
  change ιMapBifunctor K S _ _ i j q h ≫ (mapBifunctorMap f (𝟙 S) _ _).f q = _
  rw [ι_mapBifunctorMap]
  simp

@[reassoc]
theorem tensorLeft_component_map {K L : Complex.{u, u} R} (S : Complex.{u, u} R)
    (f : K ⟶ L) (i j q : ℤ) (h : i + j = q) :
    ιTensorObj S K i j q h ≫ (S ◁ f).f q =
      (S.X i ◁ f.f j) ≫ ιTensorObj S L i j q h := by
  change ιMapBifunctor S K _ _ i j q h ≫ (mapBifunctorMap (𝟙 S) f _ _).f q = _
  rw [ι_mapBifunctorMap]
  simp

namespace GradedAction

variable {A : Algebra R} {K : Complex.{u, u} R} (ρ : GradedAction A K)

theorem action_one_smul : (Mon_Class.one (X := A.X)) ▷ K ≫ ρ.action = (λ_ K).hom := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply (cancel_epi ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) p).map
    (λ_ K).inv)).1
  change (λ_ K).inv.f p ≫ ((Mon_Class.one (X := A.X) ▷ K).f p ≫ ρ.action.f p) =
    (λ_ K).inv.f p ≫ (λ_ K).hom.f p
  have hid : (λ_ K).inv.f p ≫ (λ_ K).hom.f p = 𝟙 _ :=
    congrArg (fun f : K ⟶ K => f.f p) (λ_ K).inv_hom_id
  rw [hid]
  have hinv : (λ_ K).inv.f p = (λ_ (K.X p)).inv ≫
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ▷ K.X p) ≫
        ιTensorObj (𝟙_ (Complex.{u, u} R)) K 0 p p (zero_add p) :=
    HomologicalComplex.leftUnitor'_inv K p
  rw [hinv]
  simp only [Category.assoc]
  rw [tensorRight_component_map_assoc,
    ← comp_whiskerRight_assoc, ι_action_f]
  exact ρ.unit_smul p

theorem action_mul_smul : multiplication A ▷ K ≫ ρ.action =
    (α_ A.X A.X K).hom ≫ A.X ◁ ρ.action ≫ ρ.action := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply mapBifunctor₁₂.hom_ext (F₁₂ := curriedTensor (ModuleCat R))
    (G := curriedTensor (ModuleCat R)) (K₁ := A.X) (K₂ := A.X) (K₃ := K)
    (c₁₂ := ComplexShape.up ℤ) (c₄ := ComplexShape.up ℤ)
  intro i j k h
  change i + j + k = q at h
  rw [mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ i j k (i + j) q rfl h]
  simp only [HomologicalComplex.comp_f, Category.assoc]
  change (ιTensorObj A.X A.X i j (i + j) rfl ▷ K.X k) ≫
    ιTensorObj (A.X ⊗ A.X) K (i + j) k q h ≫ (multiplication A ▷ K).f q ≫ ρ.action.f q =
      (ιTensorObj A.X A.X i j (i + j) rfl ▷ K.X k) ≫
        ιTensorObj (A.X ⊗ A.X) K (i + j) k q h ≫
          (α_ A.X A.X K).hom.f q ≫ (A.X ◁ ρ.action).f q ≫ ρ.action.f q
  rw [tensorRight_component_map_assoc, ← comp_whiskerRight_assoc,
    ι_action_f, ιTensorObj_associator_hom_assoc,
    tensorLeft_component_map_assoc, ← whiskerLeft_comp_assoc, ι_action_f, ι_action_f]
  exact ρ.mul_smul i j k q h

def toModule : LeftModule A where
  X := K
  mod := {
    smul := ρ.action
    one_smul' := ρ.action_one_smul
    mul_smul' := ρ.action_mul_smul }

end GradedAction

theorem actionComponent_unit (A : Algebra R) (M : LeftModule A) (p : ℤ) :
    (λ_ (M.X.X p)).inv ≫ (algebraUnitComponent A ▷ M.X.X p) ≫
      actionComponent M 0 p p (zero_add p) = 𝟙 _ := by
  have hunit : (Mon_Class.one (X := A.X)) ▷ M.X ≫ actionMap M = (λ_ M.X).hom :=
    Mod_Class.one_smul (M := A.X) M.X
  have h := congrArg (fun f : (𝟙_ (Complex.{u, u} R)) ⊗ M.X ⟶ M.X =>
    (λ_ M.X).inv.f p ≫ f.f p) hunit
  change (λ_ M.X).inv.f p ≫
    ((Mon_Class.one (X := A.X) ▷ M.X).f p ≫ (actionMap M).f p) =
      (λ_ M.X).inv.f p ≫ (λ_ M.X).hom.f p at h
  have hinv : (λ_ M.X).inv.f p = (λ_ (M.X.X p)).inv ≫
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ▷ M.X.X p) ≫
        ιTensorObj (𝟙_ (Complex.{u, u} R)) M.X 0 p p (zero_add p) :=
    HomologicalComplex.leftUnitor'_inv M.X p
  conv_lhs at h => rw [hinv]
  simp only [Category.assoc] at h
  rw [tensorRight_component_map_assoc, ← comp_whiskerRight_assoc] at h
  have hid : (λ_ M.X).inv.f p ≫ (λ_ M.X).hom.f p = 𝟙 _ :=
    congrArg (fun f : M.X ⟶ M.X => f.f p) (λ_ M.X).inv_hom_id
  exact h.trans hid

theorem actionComponent_assoc (A : Algebra R) (M : LeftModule A)
    (i j k q : ℤ) (h : i + j + k = q) :
    (actionComponent (regularModule A) i j (i + j) rfl ▷ M.X.X k) ≫
        actionComponent M (i + j) k q h =
      (α_ (A.X.X i) (A.X.X j) (M.X.X k)).hom ≫
        (A.X.X i ◁ actionComponent M j k (j + k) rfl) ≫
          actionComponent M i (j + k) q (by omega) := by
  have hmul : multiplication A ▷ M.X ≫ actionMap M =
      (α_ A.X A.X M.X).hom ≫ A.X ◁ actionMap M ≫ actionMap M :=
    Mod_Class.mul_smul (M := A.X) M.X
  have hh := congrArg (fun f : (A.X ⊗ A.X) ⊗ M.X ⟶ M.X =>
    (ιTensorObj A.X A.X i j (i + j) rfl ▷ M.X.X k) ≫
      ιTensorObj (A.X ⊗ A.X) M.X (i + j) k q h ≫ f.f q) hmul
  simp only [HomologicalComplex.comp_f] at hh
  rw [tensorRight_component_map_assoc, ← comp_whiskerRight_assoc,
    ιTensorObj_associator_hom_assoc, tensorLeft_component_map_assoc,
    ← whiskerLeft_comp_assoc] at hh
  exact hh

theorem actionComponent_assoc_middle (A : Algebra R) (M : LeftModule A)
    (i j k jk q : ℤ) (hjk : j + k = jk) (h : i + j + k = q) :
    (actionComponent (regularModule A) i j (i + j) rfl ▷ M.X.X k) ≫
        actionComponent M (i + j) k q h =
      (α_ (A.X.X i) (A.X.X j) (M.X.X k)).hom ≫
        (A.X.X i ◁ actionComponent M j k jk hjk) ≫
          actionComponent M i jk q (by omega) := by
  subst jk
  exact actionComponent_assoc A M i j k q h

theorem actionComponent_comm_d_indices {A : Algebra R} (M : LeftModule A)
    (i j p q : ℤ) (hij : i + j = p) (hpq : p + 1 = q) :
    actionComponent M i j p hij ≫ M.X.d p q =
      (A.X.d i (i + 1) ▷ M.X.X j) ≫ actionComponent M (i + 1) j q (by omega) +
        i.negOnePow • ((A.X.X i ◁ M.X.d j (j + 1)) ≫
          actionComponent M i (j + 1) q (by omega)) := by
  subst p
  exact actionComponent_comm_d M i j q hpq

namespace GradedAction

variable {A : Algebra R} {K : Complex.{u, u} R}

def ofModule (M : LeftModule A) : GradedAction A M.X where
  component := actionComponent M
  comm_d := actionComponent_comm_d M
  unit_smul := actionComponent_unit A M
  mul_smul := actionComponent_assoc A M

@[simp]
theorem actionComponent_toModule (ρ : GradedAction A K) (i j q : ℤ) (h : i + j = q) :
    actionComponent ρ.toModule i j q h = ρ.component i j q h := by
  exact ρ.ι_action_f i j q h

@[ext]
theorem ext (ρ σ : GradedAction A K)
    (h : ∀ (i j q : ℤ) (hij : i + j = q), ρ.component i j q hij = σ.component i j q hij) :
    ρ = σ := by
  cases ρ
  cases σ
  congr
  funext i j q hij
  exact h i j q hij

def equivModuleClass (A : Algebra R) (K : Complex.{u, u} R) :
    GradedAction A K ≃ Mod_Class A.X K where
  toFun ρ := ρ.toModule.mod
  invFun m := letI := m; ofModule (⟨K⟩ : LeftModule A)
  left_inv ρ := by
    apply ext
    intro i j q h
    exact actionComponent_toModule ρ i j q h
  right_inv m := by
    letI := m
    apply Mod_Class.ext
    apply HomologicalComplex.Hom.ext
    funext q
    apply mapBifunctor.hom_ext (K₁ := A.X) (K₂ := K)
      (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
    intro i j h
    change ιTensorObj A.X K i j q h ≫ (ofModule (⟨K⟩ : LeftModule A)).action.f q =
      ιTensorObj A.X K i j q h ≫ m.smul.f q
    rw [ι_action_f]
    rfl

end GradedAction

end DGAlgebra

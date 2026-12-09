import DGAlgebra.TensorCochain
import DGAlgebra.ModuleLinear

/-! Right tensoring on the signed A-linear Hom complexes of DG modules. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R]

@[reassoc]
theorem ιTensorObj_associator_hom (K L S : Complex.{u, u} R) (i j k q : ℤ)
    (h : i + j + k = q) :
    (ιTensorObj K L i j (i + j) rfl ▷ S.X k) ≫
        ιTensorObj (K ⊗ L) S (i + j) k q h ≫ (α_ K L S).hom.f q =
      (α_ (K.X i) (L.X j) (S.X k)).hom ≫
        (K.X i ◁ ιTensorObj L S j k (j + k) rfl) ≫
          ιTensorObj K (L ⊗ S) i (j + k) q (by omega) := by
  have h' := ι_mapBifunctorAssociatorX_hom
    (curriedAssociatorNatIso (ModuleCat R)) K L S
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) i j k q h
  rw [mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ i j k (i + j) q rfl h,
    mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ i j k (j + k) q rfl (by
      change i + (j + k) = q
      omega)] at h'
  exact h'

@[reassoc]
theorem ιTensorObj_associator_inv (K L S : Complex.{u, u} R) (i j k q : ℤ)
    (h : i + j + k = q) :
    (K.X i ◁ ιTensorObj L S j k (j + k) rfl) ≫
        ιTensorObj K (L ⊗ S) i (j + k) q (by omega) ≫ (α_ K L S).inv.f q =
      (α_ (K.X i) (L.X j) (S.X k)).inv ≫
        (ιTensorObj K L i j (i + j) rfl ▷ S.X k) ≫
          ιTensorObj (K ⊗ L) S (i + j) k q h := by
  apply (cancel_epi (α_ (K.X i) (L.X j) (S.X k)).hom).1
  rw [← ιTensorObj_associator_hom_assoc K L S i j k q h]
  have hid : (α_ K L S).hom.f q ≫ (α_ K L S).inv.f q = 𝟙 _ :=
    congrArg (fun f : (K ⊗ L) ⊗ S ⟶ (K ⊗ L) ⊗ S => f.f q) (α_ K L S).hom_inv_id
  simp only [Iso.hom_inv_id_assoc]
  rw [hid]
  rfl

variable {A : Algebra R}

theorem rightTensor_actionComponent (M : LeftModule A) (S : Complex.{u, u} R)
    (i j k q : ℤ) (h : i + j + k = q) :
    (A.X.X i ◁ ιTensorObj M.X S j k (j + k) rfl) ≫
        actionComponent (InternalModule.rightTensor M S) i (j + k) q (by omega) =
      (α_ (A.X.X i) (M.X.X j) (S.X k)).inv ≫
        (actionComponent M i j (i + j) rfl ▷ S.X k) ≫
          ιTensorObj M.X S (i + j) k q h := by
  change (A.X.X i ◁ ιTensorObj M.X S j k (j + k) rfl) ≫
    (ιTensorObj A.X (M.X ⊗ S) i (j + k) q (by omega) ≫
      ((α_ A.X M.X S).inv.f q ≫ (actionMap M ▷ S).f q)) = _
  rw [ιTensorObj_associator_inv_assoc]
  change _ = (α_ (A.X.X i) (M.X.X j) (S.X k)).inv ≫ _
  congr 1
  change (ιTensorObj A.X M.X i j (i + j) rfl ▷ S.X k) ≫
    ιTensorObj (A.X ⊗ M.X) S (i + j) k q h ≫
      (mapBifunctorMap (actionMap M) (𝟙 S) _ _).f q = _
  rw [ι_mapBifunctorMap]
  change (ιTensorObj A.X M.X i j (i + j) rfl ▷ S.X k) ≫
    ((actionMap M).f (i + j) ▷ S.X k) ≫ (M.X.X (i + j) ◁ 𝟙 (S.X k)) ≫ _ = _
  rw [whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc]
  rfl

theorem rightTensor_actionCochain (M : LeftModule A) (S : Complex.{u, u} R)
    (i : ℤ) (a : A.X.X i) :
    actionCochain (InternalModule.rightTensor M S) i a =
      tensorRightCochain (actionCochain M i a) S := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := M.X) (K₂ := S)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
  intro j k hjk
  change j + k = p at hjk
  subst p
  rw [ι_tensorRightCochain_v _ _ j k (j + k) q (i + j) rfl hpq (by omega)]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m s
  have h := congrArg
    (fun f : A.X.X i ⊗ (M.X.X j ⊗ S.X k) ⟶ (M.X ⊗ S).X q =>
      f (a ⊗ₜ[R] (m ⊗ₜ[R] s)))
    (rightTensor_actionComponent M S i j k q (by omega))
  simpa [actionCochain, homogeneousAction, ModuleCat.comp_apply, TensorProduct.curry_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_inv_apply] using h

theorem isALinear_tensorRightCochain {M N : LeftModule A} {n : ℤ}
    {f : Cochain M.X N.X n} (hf : IsALinear f) (S : Complex.{u, u} R) :
    IsALinear (M := InternalModule.rightTensor M S) (N := InternalModule.rightTensor N S)
      (tensorRightCochain f S) := by
  intro i t hit a
  have h := congrArg (fun g : Cochain M.X N.X t => tensorRightCochain g S) (hf i t hit a)
  simpa only [rightTensor_actionCochain, tensorRightCochain_comp,
    tensorRightCochain_units_smul] using h

def tensorRightModuleCochain {M N : LeftModule A} {n : ℤ}
    (f : aLinearCochains M N n) (S : Complex.{u, u} R) :
    aLinearCochains (InternalModule.rightTensor M S) (InternalModule.rightTensor N S) n :=
  ⟨tensorRightCochain f.val S, isALinear_tensorRightCochain f.property S⟩

def tensorRightModuleCochainLinearMap (M N : LeftModule A) (S : Complex.{u, u} R) (n : ℤ) :
    aLinearCochains M N n →ₗ[R]
      aLinearCochains (InternalModule.rightTensor M S) (InternalModule.rightTensor N S) n where
  toFun f := tensorRightModuleCochain f S
  map_add' f g := Subtype.ext (tensorRightCochain_add f.val g.val S)
  map_smul' r f := Subtype.ext (tensorRightCochain_smul r f.val S)

theorem tensorRightModuleCochain_δ {M N : LeftModule A} {n : ℤ}
    (f : aLinearCochains M N n) (S : Complex.{u, u} R) :
    moduleHomDifferential _ _ n (n + 1) (tensorRightModuleCochain f S) =
      tensorRightModuleCochain (moduleHomDifferential M N n (n + 1) f) S :=
  Subtype.ext (tensorRightCochain_δ f.val S)

/-- Right tensoring induces a morphism between the actual A-linear Hom complexes. -/
def tensorRightModuleHom (M N : LeftModule A) (S : Complex.{u, u} R) :
    moduleHomComplex M N ⟶
      moduleHomComplex (InternalModule.rightTensor M S) (InternalModule.rightTensor N S) where
  f n := ModuleCat.ofHom (tensorRightModuleCochainLinearMap M N S n)
  comm' n m h := by
    change n + 1 = m at h
    subst m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact tensorRightModuleCochain_δ f S

theorem ModuleHomotopic.tensorRight {M N : LeftModule A} {f g : M ⟶ N}
    (h : ModuleHomotopic f g) (S : Complex.{u, u} R) :
    ModuleHomotopic ((InternalModule.rightTensorFunctor S).map f)
      ((InternalModule.rightTensorFunctor S).map g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨tensorRightModuleCochain s S, ?_⟩
  change δ (-1) 0 (tensorRightCochain s.val S) = _
  have ht : δ (-1) 0 (tensorRightCochain s.val S) =
      tensorRightCochain (δ (-1) 0 s.val) S := by
    simpa using tensorRightCochain_δ s.val S
  rw [ht, hs]
  have hsub := (tensorRightCochainLinearMap M.X N.X S 0).map_sub
    (Cochain.ofHom f.hom) (Cochain.ofHom g.hom)
  change tensorRightCochain (Cochain.ofHom f.hom - Cochain.ofHom g.hom) S =
    tensorRightCochain (Cochain.ofHom f.hom) S -
      tensorRightCochain (Cochain.ofHom g.hom) S at hsub
  rw [hsub, tensorRightCochain_ofHom, tensorRightCochain_ofHom]
  rfl

instance tensorRightFunctor_additive (S : Complex.{u, u} R) :
    (InternalModule.rightTensorFunctor (A := A.X) S).Additive where
  map_add := by
    intro M N f g
    apply Mod_.hom_ext
    change (f.hom + g.hom) ▷ S = f.hom ▷ S + g.hom ▷ S
    simp

instance tensorRightFunctor_linear (S : Complex.{u, u} R) :
    (InternalModule.rightTensorFunctor (A := A.X) S).Linear R where
  map_smul f r := by
    apply Mod_.hom_ext
    apply Cochain.ofHom_injective
    change Cochain.ofHom ((r • f.hom) ▷ S) = Cochain.ofHom (r • (f.hom ▷ S))
    rw [← tensorRightCochain_ofHom, cochain_ofHom_smul, tensorRightCochain_smul,
      cochain_ofHom_smul, tensorRightCochain_ofHom]

/-- Tensoring descends through A-linear homotopies. -/
def tensorRightHomotopyFunctor (S : Complex.{u, u} R) :
    ModuleHomotopyCategory A ⥤ ModuleHomotopyCategory A :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation A)
    (InternalModule.rightTensorFunctor S ⋙ toModuleHomotopy A)
    (fun _ _ _ _ h => (toModuleHomotopy_map_eq_iff A _ _).2 (h.tensorRight S))

def tensorRightHomotopyFactors (S : Complex.{u, u} R) :
    toModuleHomotopy A ⋙ tensorRightHomotopyFunctor (A := A) S ≅
      InternalModule.rightTensorFunctor S ⋙ toModuleHomotopy A :=
  CategoryTheory.Quotient.lift.isLift _ _ _

instance tensorRightHomotopyFunctor_additive (S : Complex.{u, u} R) :
    (tensorRightHomotopyFunctor (A := A) S).Additive where
  map_add := by
    rintro ⟨M⟩ ⟨N⟩ f g
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
    obtain ⟨g, rfl⟩ := (toModuleHomotopy A).map_surjective g
    rw [← Functor.map_add]
    change (toModuleHomotopy A).map ((InternalModule.rightTensorFunctor S).map (f + g)) =
      (toModuleHomotopy A).map ((InternalModule.rightTensorFunctor S).map f) +
        (toModuleHomotopy A).map ((InternalModule.rightTensorFunctor S).map g)
    rw [Functor.map_add, Functor.map_add]

instance tensorRightHomotopyFunctor_linear (S : Complex.{u, u} R) :
    (tensorRightHomotopyFunctor (A := A) S).Linear R where
  map_smul := by
    rintro ⟨M⟩ ⟨N⟩ f r
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
    rw [← Functor.map_smul]
    change (toModuleHomotopy A).map ((InternalModule.rightTensorFunctor S).map (r • f)) =
      r • (toModuleHomotopy A).map ((InternalModule.rightTensorFunctor S).map f)
    rw [Functor.map_smul, Functor.map_smul]

end DGAlgebra

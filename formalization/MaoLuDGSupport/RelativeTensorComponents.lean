import MaoLuDGSupport.RightModuleCochain
import MaoLuDGSupport.RelativeTensorCochainDesc
import MaoLuDGSupport.ComplexTensorTripleExt

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

@[reassoc]
theorem relativeTensorActionRight_component (M : RightModule A) (N : LeftModule A)
    (i j k p : ℤ) (h : i + j + k = p) :
    (ιTensorObj M.X A.X i j (i + j) rfl ▷ N.X.X k) ≫
        ιTensorObj (M.X ⊗ A.X) N.X (i + j) k p h ≫
          (relativeTensorActionRight M N).f p =
      (rightActionComponent M i j (i + j) rfl ▷ N.X.X k) ≫
        ιTensorObj M.X N.X (i + j) k p h := by
  change _ ≫ _ ≫ (M.actRight ▷ N.X).f p = _
  rw [ιTensorObj_whiskerRight_f, ← comp_whiskerRight_assoc]
  rfl

@[reassoc]
theorem relativeTensorActionLeft_component (M : RightModule A) (N : LeftModule A)
    (i j k p : ℤ) (h : i + j + k = p) :
    (ιTensorObj M.X A.X i j (i + j) rfl ▷ N.X.X k) ≫
        ιTensorObj (M.X ⊗ A.X) N.X (i + j) k p h ≫
          (relativeTensorActionLeft M N).f p =
      (α_ (M.X.X i) (A.X.X j) (N.X.X k)).hom ≫
        (M.X.X i ◁ actionComponent N j k (j + k) rfl) ≫
          ιTensorObj M.X N.X i (j + k) p (by omega) := by
  change _ ≫ _ ≫ ((α_ M.X A.X N.X).hom.f p ≫ (M.X ◁ actionMap N).f p) = _
  rw [ιTensorObj_associator_hom_assoc, ιTensorObj_whiskerLeft_f,
    ← whiskerLeft_comp_assoc]
  rfl

theorem isRelativeTensorBalanced_of_components (M : RightModule A) (N : LeftModule A)
    {K : Complex.{u, u} R} {n : ℤ} (t : Cochain (M.X ⊗ N.X) K n)
    (ht : ∀ (i j k q : ℤ) (h : i + j + k + n = q),
      (rightActionComponent M i j (i + j) rfl ▷ N.X.X k) ≫
          ιTensorObj M.X N.X (i + j) k (i + j + k) rfl ≫
            t.v (i + j + k) q h =
        (α_ (M.X.X i) (A.X.X j) (N.X.X k)).hom ≫
          (M.X.X i ◁ actionComponent N j k (j + k) rfl) ≫
            ιTensorObj M.X N.X i (j + k) (i + j + k) (by omega) ≫
              t.v (i + j + k) q h) : IsRelativeTensorBalanced M N t := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.ofHom_v]
  apply complexTensorTripleLeft_hom_ext M.X A.X N.X p
  intro i j k h
  subst p
  rw [relativeTensorActionRight_component_assoc, relativeTensorActionLeft_component_assoc]
  exact ht i j k q hpq

theorem relativeTensor_balanced_components (M : RightModule A) (N : LeftModule A)
    (i j k p : ℤ) (h : i + j + k = p) :
    (rightActionComponent M i j (i + j) rfl ▷ N.X.X k) ≫
        ιTensorObj M.X N.X (i + j) k p h ≫ (relativeTensorπ M N).f p =
      (α_ (M.X.X i) (A.X.X j) (N.X.X k)).hom ≫
        (M.X.X i ◁ actionComponent N j k (j + k) rfl) ≫
          ιTensorObj M.X N.X i (j + k) p (by omega) ≫ (relativeTensorπ M N).f p := by
  have he := congrArg (fun f =>
    (ιTensorObj M.X A.X i j (i + j) rfl ▷ N.X.X k) ≫
      ιTensorObj (M.X ⊗ A.X) N.X (i + j) k p h ≫ HomologicalComplex.Hom.f f p)
      (relativeTensor_balanced M N)
  simpa only [HomologicalComplex.comp_f, relativeTensorActionRight_component_assoc,
    relativeTensorActionLeft_component_assoc] using he

end DGAlgebra

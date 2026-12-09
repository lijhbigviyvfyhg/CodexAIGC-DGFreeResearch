import MaoLuTensorAction.Support.BimoduleTensorStrength
import MaoLuTensorAction.Support.ModuleDGFunctorToModuleDerived
import MaoLuDGSupport.RelativeTensorDGFunctor

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

@[reassoc]
theorem bimoduleTensorRightTensorIso_inv_π (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    (bimoduleTensorπ P M ▷ T) ≫ (bimoduleTensorRightTensorIso P M T).inv.hom =
      (α_ P.X M.X T).hom ≫ bimoduleTensorπ P (InternalModule.rightTensor M T) := by
  letI : IsIso (bimoduleTensorRightTensorIso P M T).hom.hom := by
    rw [bimoduleTensorRightTensorIso_hom_hom]
    infer_instance
  have hi : (bimoduleTensorRightTensorIso P M T).inv.hom ≫
      (bimoduleTensorRightTensorIso P M T).hom.hom = 𝟙 _ :=
    congrArg Mod_.Hom.hom (bimoduleTensorRightTensorIso P M T).inv_hom_id
  apply (cancel_mono (bimoduleTensorRightTensorIso P M T).hom.hom).1
  simp only [Category.assoc]
  erw [hi, Category.comp_id, bimoduleTensorRightTensorIso_hom_hom,
    bimoduleTensorStrengthUnderlyingIso_π P M T, Iso.hom_inv_id_assoc]

def bimoduleTensorHomTranspose (P : Bimod B A) (M N : LeftModule A) :
    InternalModule.rightTensor ((bimoduleTensorModuleFunctor P).obj M) (moduleHomComplex M N) ⟶
      (bimoduleTensorModuleFunctor P).obj N :=
  (bimoduleTensorRightTensorIso P M (moduleHomComplex M N)).inv ≫
    (bimoduleTensorModuleFunctor P).map (moduleHomEvaluation M N)

@[reassoc]
theorem bimoduleTensorHomTranspose_π (P : Bimod B A) (M N : LeftModule A) :
    (bimoduleTensorπ P M ▷ moduleHomComplex M N) ≫ (bimoduleTensorHomTranspose P M N).hom =
      (α_ P.X M.X (moduleHomComplex M N)).hom ≫
        (P.X ◁ (moduleHomEvaluation M N).hom) ≫ bimoduleTensorπ P N := by
  change (bimoduleTensorπ P M ▷ moduleHomComplex M N) ≫
    ((bimoduleTensorRightTensorIso P M (moduleHomComplex M N)).inv.hom ≫
      ((bimoduleTensorModuleFunctor P).map (moduleHomEvaluation M N)).hom) = _
  rw [← Category.assoc, bimoduleTensorRightTensorIso_inv_π, Category.assoc,
    bimoduleTensorπ_map P (moduleHomEvaluation M N)]

def bimoduleTensorHomComplexMap (P : Bimod B A) (M N : LeftModule A) :
    moduleHomComplex M N ⟶ moduleHomComplex ((bimoduleTensorModuleFunctor P).obj M)
      ((bimoduleTensorModuleFunctor P).obj N) :=
  moduleTensorCurry (bimoduleTensorHomTranspose P M N)

def bimoduleTensorCochainLinearMap (P : Bimod B A) (M N : LeftModule A) (n : ℤ) :
    aLinearCochains M N n →ₗ[R]
      aLinearCochains ((bimoduleTensorModuleFunctor P).obj M) ((bimoduleTensorModuleFunctor P).obj N) n :=
  ((bimoduleTensorHomComplexMap P M N).f n).hom

theorem bimoduleTensorCochainLinearMap_differential (P : Bimod B A) {M N : LeftModule A}
    {n : ℤ} (f : aLinearCochains M N n) :
    moduleHomDifferential ((bimoduleTensorModuleFunctor P).obj M) ((bimoduleTensorModuleFunctor P).obj N)
        n (n + 1) (bimoduleTensorCochainLinearMap P M N n f) =
      bimoduleTensorCochainLinearMap P M N (n + 1) (moduleHomDifferential M N n (n + 1) f) :=
  congrArg (fun k : (moduleHomComplex M N).X n ⟶
      (moduleHomComplex ((bimoduleTensorModuleFunctor P).obj M) ((bimoduleTensorModuleFunctor P).obj N)).X (n + 1) =>
        k f) ((bimoduleTensorHomComplexMap P M N).comm n (n + 1))

theorem bimoduleTensorCochainLinearMap_v (P : Bimod B A) {M N : LeftModule A} {n : ℤ}
    (f : aLinearCochains M N n) (p q : ℤ) (h : p + n = q)
    (m : ((bimoduleTensorModuleFunctor P).obj M).X.X p) :
    (bimoduleTensorCochainLinearMap P M N n f).val.v p q h m =
      (n * p).negOnePow • (bimoduleTensorHomTranspose P M N).hom.f q
        (ιTensorObj ((bimoduleTensorModuleFunctor P).obj M).X (moduleHomComplex M N) p n q h (m ⊗ₜ[R] f)) :=
  complexLeftCurry_v (bimoduleTensorHomTranspose P M N).hom n f p q h m

end DGAlgebra

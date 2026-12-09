import MaoLuTensorShift.TensorShiftFactors
import MaoLuTensorShift.ModuleScalarIso

namespace MaoLuTensorShift
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual
open MaoLuConstantModules MaoLuCentralBimod MaoLuBimod MaoLuDerivedTensor
noncomputable section

theorem intertwining_comp_three {C : Type*} [Category C] {X₀ X₁ X₂ X₃ : C}
    (a₀ : X₀⟶X₀) (a₁ : X₁⟶X₁) (a₂ : X₂⟶X₂) (a₃ : X₃⟶X₃)
    (c : X₀⟶X₁) (u : X₁⟶X₂) (v : X₂⟶X₃)
    (h₁ : a₀≫c=c≫a₁) (h₂ : a₁≫u=u≫a₂) (h₃ : a₂≫v=v≫a₃) :
    a₀≫(c≫u≫v)=(c≫u≫v)≫a₃ := by
  calc
    _=(a₀≫c)≫u≫v := by simp only [Category.assoc]
    _=(c≫a₁)≫u≫v := congrArg (fun z => z≫u≫v) h₁
    _=c≫(a₁≫u)≫v := by simp only [Category.assoc]
    _=c≫(u≫a₂)≫v := congrArg (fun z => c≫z≫v) h₂
    _=c≫u≫(a₂≫v) := by simp only [Category.assoc]
    _=c≫u≫(v≫a₃) := congrArg (fun z => c≫u≫z) h₃
    _=_ := by simp only [Category.assoc]

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def tensorCentralShiftComplexIso (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (n : ℤ) :
    (centralTensor P (centralShift (R := R) (S := S) n)).X≅P.X⟦n⟧ :=
  tensorShiftBaseIso P n ≪≫tensorShiftTranslationIso P n ≪≫tensorShiftRegularIso P n

theorem tensorCentralShiftComplexIso_scalar
    (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (n : ℤ) (s : S) :
    (scalarEnd ((forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra S)).obj
      (centralTensor P (centralShift (R := R) (S := S) n))) s).hom≫(tensorCentralShiftComplexIso P n).hom=
      (tensorCentralShiftComplexIso P n).hom≫
        (scalarEnd (shiftModule ((forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra S)).obj P) n) s).hom := by
  dsimp only [tensorCentralShiftComplexIso,Iso.trans_hom]
  have h := intertwining_comp_three (C := Complex R) _ _ _ _
    (tensorShiftBaseIso P n).hom (tensorShiftTranslationIso P n).hom (tensorShiftRegularIso P n).hom
    (tensorShiftBase_scalar P n s) (tensorShiftTranslation_scalar P n s) (tensorShiftRegular_scalar P n s)
  exact h.trans (congrArg (fun z =>
    ((tensorShiftBaseIso P n).hom≫(tensorShiftTranslationIso P n).hom≫(tensorShiftRegularIso P n).hom)≫z)
      (tensorShiftTarget_scalar P n s))

def tensorCentralShiftModuleIso (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (n : ℤ) :
    (forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra S)).obj
      (centralTensor P (centralShift (R := R) (S := S) n))≅
      shiftModule ((forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra S)).obj P) n :=
  moduleIsoOfScalar (tensorCentralShiftComplexIso P n) (tensorCentralShiftComplexIso_scalar P n)

end
end MaoLuTensorShift

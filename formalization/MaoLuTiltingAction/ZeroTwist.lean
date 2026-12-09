import MaoLuTiltingAction.CompactTransport

namespace MaoLuTiltingAction
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuDual
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem zeroTwistMC (M : LeftModule A) :
    δ 1 2 (0 : aLinearCochains M M 1).val+
      (0 : aLinearCochains M M 1).val.comp (n₁₂ := 2) (0 : aLinearCochains M M 1).val (by omega)=0 := by
  change δ 1 2 (0 : Cochain M.X M.X 1)+(0 : Cochain M.X M.X 1).comp (n₁₂ := 2) 0 (by omega)=0
  simp

def zeroTwistComplexIso (M : LeftModule A) : (twistModule M 0 (zeroTwistMC M)).X ≅ M.X :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro p q hpq
    change (𝟙 _) ≫ M.X.d p q=(twistComplex M 0 (zeroTwistMC M)).d p q ≫ 𝟙 _
    rw [twistComplex_d M 0 (zeroTwistMC M) p q hpq]
    change (𝟙 _) ≫ M.X.d p q=(M.X.d p q+0) ≫ 𝟙 _
    simp only [Category.id_comp,Category.comp_id,add_zero])

def zeroTwistIso (M : LeftModule A) : twistModule M 0 (zeroTwistMC M) ≅ M := by
  let e := zeroTwistComplexIso M
  letI : IsMod_Hom A.X e.hom :=
    (isModHom_iff_actionComponent (M := twistModule M 0 (zeroTwistMC M)) (N := M) e.hom).2 (by
      intro i j q h
      have hs : actionComponent (twistModule M 0 (zeroTwistMC M)) i j q h=actionComponent M i j q h :=
        GradedAction.actionComponent_toModule (twistGradedAction M 0 (zeroTwistMC M)) i j q h
      change actionComponent (twistModule M 0 (zeroTwistMC M)) i j q h ≫ 𝟙 _=
        (A.X.X i ◁ 𝟙 _) ≫ actionComponent M i j q h
      simp only [Category.comp_id,whiskerLeft_id,Category.id_comp,hs])
  exact InternalModule.isoOfUnderlyingIso (M := twistModule M 0 (zeroTwistMC M)) (N := M) e

def regularCellData (A : DGAlgebra.Algebra R) : FiniteCellData A 1 where
  perturbation := 0
  mc := zeroTwistMC _
  lower _ _ _ := rfl

def regularVectorOneIso (A : DGAlgebra.Algebra R) : regularVectorModule A 1 ≅ regularModule A where
  hom := regularVectorEval A 1 0
  inv := regularVectorInj A 1 0
  hom_inv_id := by simpa only [Fin.sum_univ_one] using regularVector_sum_eval_inj A 1
  inv_hom_id := by simpa using regularVectorInj_eval A 1 0 0

def regularCellSourceIso (A : DGAlgebra.Algebra R) : (regularCellData A).source ≅ regularModule A :=
  zeroTwistIso (regularVectorModule A 1) ≪≫ regularVectorOneIso A

end
end MaoLuTiltingAction

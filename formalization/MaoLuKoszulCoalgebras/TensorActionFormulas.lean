import MaoLuKoszulCoalgebras.TensorTwistedModules
import MaoLuDual.TwistMaps

namespace MaoLuKoszulCoalgebras
open Module CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual MaoLuCY
open scoped TensorProduct
noncomputable section
variable {k : Type} [Field k] {A : DGAlgebra.Algebra k}

theorem module_map_homogeneousAction {M N : LeftModule A} (f : M⟶N)
    (i j q : ℤ) (h : i+j=q) (a : A.X.X i) (x : M.X.X j) :
    f.hom.f q (homogeneousAction M i j q h a x)=
      homogeneousAction N i j q h a (f.hom.f j x) := by
  have he := (isModHom_iff_actionComponent f.hom).1 inferInstance i j q h
  exact congrArg (fun g : A.X.X i⊗M.X.X j⟶N.X.X q => g (a⊗ₜ[k]x)) he

theorem pairSource_action (c : MaurerPair A) (i j q : ℤ) (h : i+j=q)
    (a : A.X.X i) (v : Fin 3→A.X.X j) (t : Fin 3) :
    homogeneousAction (pairCellData c).source i j q h a v t=mulElem A i j q h a (v t) := by
  change actionComponent (finiteTwisted3 (operatorMaurerPair c)) i j q h (a⊗ₜ[k]v) t=_
  erw [twistModule_actionComponent]
  change actionComponent (regularVectorGradedAction A 3).toModule i j q h (a⊗ₜ[k]v) t=_
  rw [GradedAction.actionComponent_toModule]
  exact regularVectorAction_apply A 3 i j q h a v t

theorem tripleSource_action (c : MaurerTriple A) (i j q : ℤ) (h : i+j=q)
    (a : A.X.X i) (v : Fin 4→A.X.X j) (t : Fin 4) :
    homogeneousAction (tripleCellData c).source i j q h a v t=mulElem A i j q h a (v t) := by
  change actionComponent (finiteTwisted4 (operatorMaurerTriple c)) i j q h (a⊗ₜ[k]v) t=_
  erw [twistModule_actionComponent]
  change actionComponent (regularVectorGradedAction A 4).toModule i j q h (a⊗ₜ[k]v) t=_
  rw [GradedAction.actionComponent_toModule]
  exact regularVectorAction_apply A 4 i j q h a v t

theorem mulElem_smul_right (i j q : ℤ) (h : i+j=q) (a : A.X.X i)
    (r : k) (b : A.X.X j) : mulElem A i j q h a (r • b)=r • mulElem A i j q h a b :=
  (congrArg ((multiplication A).f q) (tmul_smul_right A.X A.X i j q h r a b)).trans
    (((multiplication A).f q).hom.map_smul r _)

theorem pairTensor_action (c : MaurerPair A) (i j q : ℤ) (h : i+j=q)
    (a : A.X.X i) (b : A.X.X j) (x : DualTruncated k 3) :
    homogeneousAction (pairTensorModule c) i j q h a (b⊗ₜ[k]x)=
      mulElem A i j q h a b⊗ₜ[k]x := by
  apply (tensorBasisCoefficients k 3 (A.X.X q)).injective
  have he := module_map_homogeneousAction (pairTensorIso c).hom i j q h a (b⊗ₜ[k]x)
  change tensorBasisCoefficients k 3 (A.X.X q)
      (homogeneousAction (pairTensorModule c) i j q h a (b⊗ₜ[k]x))=
      homogeneousAction (pairCellData c).source i j q h a
        (tensorBasisCoefficients k 3 (A.X.X j) (b⊗ₜ[k]x)) at he
  rw [he]
  funext t
  rw [pairSource_action,tensorBasisCoefficients_tmul,tensorBasisCoefficients_tmul,
    mulElem_smul_right]

theorem tripleTensor_action (c : MaurerTriple A) (i j q : ℤ) (h : i+j=q)
    (a : A.X.X i) (b : A.X.X j) (x : DualTruncated k 4) :
    homogeneousAction (tripleTensorModule c) i j q h a (b⊗ₜ[k]x)=
      mulElem A i j q h a b⊗ₜ[k]x := by
  apply (tensorBasisCoefficients k 4 (A.X.X q)).injective
  have he := module_map_homogeneousAction (tripleTensorIso c).hom i j q h a (b⊗ₜ[k]x)
  change tensorBasisCoefficients k 4 (A.X.X q)
      (homogeneousAction (tripleTensorModule c) i j q h a (b⊗ₜ[k]x))=
      homogeneousAction (tripleCellData c).source i j q h a
        (tensorBasisCoefficients k 4 (A.X.X j) (b⊗ₜ[k]x)) at he
  rw [he]
  funext t
  rw [tripleSource_action,tensorBasisCoefficients_tmul,tensorBasisCoefficients_tmul,
    mulElem_smul_right]

end
end MaoLuKoszulCoalgebras

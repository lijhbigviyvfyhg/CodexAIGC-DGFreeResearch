import MaoLuExtKernelGraphs.KoszulScalarEndomorphisms

namespace MaoLuExtKernelGraphs
open CategoryTheory DGAlgebra MaoLuKoszulDual MaoLuKoszulEvaluation MaoLuResidueParameters
open MaoLuBimoduleBidual MaoLuExt
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {A : DGAlgebra.Algebra k}

def homKernelRightScalarEndEquiv (T : Bimod A A)
    (hT : IsKProjective (InternalBimodule.toLeftModule T))
    [(moduleHomFunctor T).IsEquivalence]
    (P : Bimod A (constantAlgebra (R := k) S))
    (eP : S ≃ₐ[k] End ((toDerived A).obj (InternalBimodule.toLeftModule P))) :
    S ≃ₐ[k] End ((toDerived A).obj (InternalBimodule.toLeftModule (fullHomObject T P))) :=
  eP.trans ((functorEndAlgEquiv (R := k) (moduleHomFunctor T)
    ((toDerived A).obj (InternalBimodule.toLeftModule P))).trans
      (conjugateEnd (R := k) ((moduleHomProjectiveFactors T hT).app (InternalBimodule.toLeftModule P))))

theorem homKernelRightScalarEndEquiv_apply (T : Bimod A A)
    (hT : IsKProjective (InternalBimodule.toLeftModule T))
    [(moduleHomFunctor T).IsEquivalence]
    (P : Bimod A (constantAlgebra (R := k) S))
    (eP : S ≃ₐ[k] End ((toDerived A).obj (InternalBimodule.toLeftModule P)))
    (heP : ∀ s, eP s = (toDerived A).map (rightScalarModuleMap P s)) (s : S) :
    homKernelRightScalarEndEquiv T hT P eP s =
      (toDerived A).map (rightScalarModuleMap (fullHomObject T P) s) := by
  let e := (moduleHomProjectiveFactors T hT).app (InternalBimodule.toLeftModule P)
  change e.inv ≫ (moduleHomFunctor T).map (eP s) ≫ e.hom = _
  rw [heP]
  have hn := (moduleHomProjectiveFactors T hT).hom.naturality (rightScalarModuleMap P s)
  change (moduleHomFunctor T).map ((toDerived A).map (rightScalarModuleMap P s)) ≫ e.hom =
    e.hom ≫ (toDerived A).map ((bimoduleHomModuleFunctor T).map (rightScalarModuleMap P s)) at hn
  rw [hn, Iso.inv_hom_id_assoc]
  exact congrArg (toDerived A).map (dgFunctor_rightScalar (bimoduleHomDGFunctor T) P s)

end

noncomputable section
open MaoLuDG MaoLuKoszulBimodules
variable (k : Type) [Field k]

instance dpicHomFunctor_isEquivalence (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A) :
    (moduleHomFunctor (dpicResolvingRepresentative A x)).IsEquivalence :=
  Functor.isEquivalence_of_iso (dpicResolvingHomInverseIso A x).symm

def originalHomKernelRightScalarEndEquiv1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    Truncated k 3 ≃ₐ[k] End ((toDerived (dgAlgebra (data1 k))).obj
      (InternalBimodule.toLeftModule (originalDPicHomKernel1 k x))) :=
  homKernelRightScalarEndEquiv _ (dpicResolvingRepresentative_projective _ x)
    (koszulBimodule1 k) (koszulRightScalarDerivedEquiv1 k)

def originalHomKernelRightScalarEndEquiv2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    Truncated k 4 ≃ₐ[k] End ((toDerived (dgAlgebra (data2 k))).obj
      (InternalBimodule.toLeftModule (originalDPicHomKernel2 k x))) :=
  homKernelRightScalarEndEquiv _ (dpicResolvingRepresentative_projective _ x)
    (koszulBimodule2 k) (koszulRightScalarDerivedEquiv2 k)

theorem originalHomKernelRightScalarEndEquiv1_apply
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) (s : Truncated k 3) :
    originalHomKernelRightScalarEndEquiv1 k x s =
      (toDerived (dgAlgebra (data1 k))).map (rightScalarModuleMap (originalDPicHomKernel1 k x) s) :=
  homKernelRightScalarEndEquiv_apply _ (dpicResolvingRepresentative_projective _ x)
    (koszulBimodule1 k) (koszulRightScalarDerivedEquiv1 k) (koszulRightScalarDerivedEquiv1_apply k) s

theorem originalHomKernelRightScalarEndEquiv2_apply
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) (s : Truncated k 4) :
    originalHomKernelRightScalarEndEquiv2 k x s =
      (toDerived (dgAlgebra (data2 k))).map (rightScalarModuleMap (originalDPicHomKernel2 k x) s) :=
  homKernelRightScalarEndEquiv_apply _ (dpicResolvingRepresentative_projective _ x)
    (koszulBimodule2 k) (koszulRightScalarDerivedEquiv2 k) (koszulRightScalarDerivedEquiv2_apply k) s

end
end MaoLuExtKernelGraphs

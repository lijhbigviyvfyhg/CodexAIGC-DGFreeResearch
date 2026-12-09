import MaoLuExtKernelGraphs.HomKernelRightActions

namespace MaoLuExtKernelGraphs
open CategoryTheory DGAlgebra MaoLuKoszulDual MaoLuKoszulEvaluation MaoLuResidueParameters
open MaoLuExt MaoLuKoszulRestricted MaoLuKoszulPerfect
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {A B : DGAlgebra.Algebra k}

def covariantHomEndAlgEquiv (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (MaoLuKoszulGenerators.rightActionUnit P)) (X : Derived B)
    (hX : retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P)) X) :
    End X ≃ₐ[k] End ((moduleHomFunctor P).obj X) := by
  let E := compactMoritaEquivalence P hP hformality
  let X' : (retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P))).FullSubcategory := ⟨X,hX⟩
  apply AlgEquiv.ofBijective (functorEndAlgHom (moduleHomFunctor P) X)
  exact ⟨E.inverse.map_injective (X := X') (Y := X'), E.inverse.map_surjective (X := X') (Y := X')⟩

def extKernelRightScalarEndEquiv (P : Bimod A (constantAlgebra (R := k) S))
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (MaoLuKoszulGenerators.rightActionUnit P))
    (N : Bimod A (constantAlgebra (R := k) S))
    (hN : retractCells ((toDerived A).obj (InternalBimodule.toLeftModule P))
      ((toDerived A).obj (InternalBimodule.toLeftModule N)))
    (eN : S ≃ₐ[k] End ((toDerived A).obj (InternalBimodule.toLeftModule N))) :
    S ≃ₐ[k] End ((toDerived (constantAlgebra (R := k) S)).obj
      (InternalBimodule.toLeftModule (fullHomObject P N))) :=
  eN.trans ((covariantHomEndAlgEquiv P hP hformality _ hN).trans
    (conjugateEnd (R := k) ((moduleHomProjectiveFactors P hP).app (InternalBimodule.toLeftModule N))))

theorem extKernelRightScalarEndEquiv_apply (P : Bimod A (constantAlgebra (R := k) S))
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (MaoLuKoszulGenerators.rightActionUnit P))
    (N : Bimod A (constantAlgebra (R := k) S))
    (hN : retractCells ((toDerived A).obj (InternalBimodule.toLeftModule P))
      ((toDerived A).obj (InternalBimodule.toLeftModule N)))
    (eN : S ≃ₐ[k] End ((toDerived A).obj (InternalBimodule.toLeftModule N)))
    (heN : ∀ s, eN s = (toDerived A).map (rightScalarModuleMap N s)) (s : S) :
    extKernelRightScalarEndEquiv P hP hformality N hN eN s =
      (toDerived (constantAlgebra (R := k) S)).map (rightScalarModuleMap (fullHomObject P N) s) := by
  let e := (moduleHomProjectiveFactors P hP).app (InternalBimodule.toLeftModule N)
  change e.inv ≫ (moduleHomFunctor P).map (eN s) ≫ e.hom = _
  rw [heN]
  have hn := (moduleHomProjectiveFactors P hP).hom.naturality (rightScalarModuleMap N s)
  change (moduleHomFunctor P).map ((toDerived A).map (rightScalarModuleMap N s)) ≫ e.hom =
    e.hom ≫ (toDerived (constantAlgebra (R := k) S)).map
      ((bimoduleHomModuleFunctor P).map (rightScalarModuleMap N s)) at hn
  rw [hn, Iso.inv_hom_id_assoc]
  exact congrArg (toDerived (constantAlgebra (R := k) S)).map
    (dgFunctor_rightScalar (bimoduleHomDGFunctor P) N s)

end

noncomputable section
open MaoLuDG MaoLuKoszulBimodules MaoLuFullEvaluation MaoLuKoszulGenerators
variable (k : Type) [Field k]

def originalExtKernelRightScalarEndEquiv1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    Truncated k 3 ≃ₐ[k] End ((toDerived (constantAlgebra (R := k) (Truncated k 3))).obj
      (InternalBimodule.toLeftModule (originalDPicExtKernel1 k x))) :=
  extKernelRightScalarEndEquiv (koszulBimodule1 k) (koszulLeft_isKProjective1 k)
    (koszulRightActionUnit1_quasiIso k) (originalDPicHomKernel1 k x)
    ((koszulCovariantSourceCells_iff1 k _).2 (originalDPicHomKernel_finite1 k x))
    (originalHomKernelRightScalarEndEquiv1 k x)

def originalExtKernelRightScalarEndEquiv2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    Truncated k 4 ≃ₐ[k] End ((toDerived (constantAlgebra (R := k) (Truncated k 4))).obj
      (InternalBimodule.toLeftModule (originalDPicExtKernel2 k x))) :=
  extKernelRightScalarEndEquiv (koszulBimodule2 k) (koszulLeft_isKProjective2 k)
    (koszulRightActionUnit2_quasiIso k) (originalDPicHomKernel2 k x)
    ((koszulCovariantSourceCells_iff2 k _).2 (originalDPicHomKernel_finite2 k x))
    (originalHomKernelRightScalarEndEquiv2 k x)

theorem originalExtKernelRightScalarEndEquiv1_apply
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) (s : Truncated k 3) :
    originalExtKernelRightScalarEndEquiv1 k x s =
      (toDerived (constantAlgebra (R := k) (Truncated k 3))).map
        (rightScalarModuleMap (originalDPicExtKernel1 k x) s) :=
  extKernelRightScalarEndEquiv_apply (koszulBimodule1 k) (koszulLeft_isKProjective1 k)
    (koszulRightActionUnit1_quasiIso k) (originalDPicHomKernel1 k x)
    ((koszulCovariantSourceCells_iff1 k _).2 (originalDPicHomKernel_finite1 k x))
    (originalHomKernelRightScalarEndEquiv1 k x) (originalHomKernelRightScalarEndEquiv1_apply k x) s

theorem originalExtKernelRightScalarEndEquiv2_apply
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) (s : Truncated k 4) :
    originalExtKernelRightScalarEndEquiv2 k x s =
      (toDerived (constantAlgebra (R := k) (Truncated k 4))).map
        (rightScalarModuleMap (originalDPicExtKernel2 k x) s) :=
  extKernelRightScalarEndEquiv_apply (koszulBimodule2 k) (koszulLeft_isKProjective2 k)
    (koszulRightActionUnit2_quasiIso k) (originalDPicHomKernel2 k x)
    ((koszulCovariantSourceCells_iff2 k _).2 (originalDPicHomKernel_finite2 k x))
    (originalHomKernelRightScalarEndEquiv2 k x) (originalHomKernelRightScalarEndEquiv2_apply k x) s

end
end MaoLuExtKernelGraphs

import MaoLuExtKernelGraphs.ExtKernelRightActions
import MaoLuRightActions.DerivedRightScalar

namespace MaoLuExtKernelGraphs
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuRightActions
open MaoLuKoszulDual MaoLuConstantModules
open CochainComplex.HomComplex
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem rightScalarModuleMap_component
    (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S))
    (s : S) (q : ℤ) (m : P.X.X q) :
    (rightScalarModuleMap P s).hom.f q m =
      rightElem P q 0 q (add_zero q) m (scalarElement s) := by
  have h := Cochain.congr_v (rightScalarModuleMap_cochain P s) q q (add_zero q)
  have hv := congrArg (fun f => f m) h
  rw [Cochain.ofHom_v] at hv
  change (rightScalarModuleMap P s).hom.f q m =
    (((bimoduleRightActionEndHom P).hom.f 0 (scalarElement s)).val.v q q (add_zero q) m) at hv
  rw [bimoduleRightActionEndHom_v] at hv
  simpa only [zero_mul, Int.negOnePow_zero, one_smul] using hv

theorem rightScalarModuleMap_eq_accepted
    (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)) (s : S) :
    rightScalarModuleMap P s = rightScalarLeftMap P s := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact (rightScalarModuleMap_component P s q m).trans (rightScalarLeftMap_component P s q m).symm

theorem derivedRightScalar_strict
    (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)) (s : S) :
    (derivedRightScalarNatRingHom (R := R) (S := S) s).app ((toDerivedBimodule _ _).obj P) =
      (derivedForgetRightActionFactors _ _).hom.app P ≫
        (toDerived (constantAlgebra (R := R) S)).map (rightScalarModuleMap P s) ≫
        (derivedForgetRightActionFactors _ _).inv.app P := by
  rw [rightScalarModuleMap_eq_accepted]
  exact NatTrans.congr_app (derivedRightScalar_precomp (R := R) (S := S) s) P

end
end MaoLuExtKernelGraphs

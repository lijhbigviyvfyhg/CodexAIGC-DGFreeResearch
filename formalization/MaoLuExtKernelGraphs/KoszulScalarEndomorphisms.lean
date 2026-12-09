import MaoLuExtKernelGraphs.RightActionScalars

namespace MaoLuExtKernelGraphs
open CategoryTheory HomologicalComplex DGAlgebra MaoLuDG MaoLuExt MaoLuResolution
open MaoLuKoszulBimodules MaoLuKoszulGenerators MaoLuKoszulDual MaoLuConstantModules MaoLuDual
open CochainComplex.HomComplex
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {D : DGData R} {n : ℕ}

theorem resolution_rightScalar_strictMap (P : FiniteSemiFree D n) (φ : S →ₐ[R] zeroEnd P) (s : S) :
    rightScalarModuleMap (resolutionBimodule P φ) s = zeroStrictMap P (φ s) := by
  apply Mod_.hom_ext
  apply Cochain.ofHom_injective
  rw [rightScalarModuleMap_cochain, MaoLuKoszulEvaluation.rightActionCurry_eq_accepted]
  change ((rightActionUnit (resolutionBimodule P φ)).hom.f 0 (scalarElement s)).val = _
  rw [rightActionUnit_value, resolution_right_cochain, endInclusionLinear_cochain,
    zeroStrictMap_hom, ← zeroEndCochain_eq_ofHom]

def resolutionActualDerivedEndEquiv (P : FiniteSemiFree D n) :
    zeroEnd P ≃ₐ[R] End ((toDerived (dgAlgebra D)).obj (vectorModule P)) :=
  (resolutionDerivedEndEquiv P).trans
    ((MaoLuResidueParameters.functorEndAlgEquiv (R := R) (derivedEquivalence (dgAlgebra D)).inverse
      ((strictToHomotopyDerived (dgAlgebra D)).obj (vectorModule P))).trans
        (conjugateEnd (R := R) ((derivedEquivalenceInverseFactors (dgAlgebra D)).app (vectorModule P))))

theorem resolutionActualDerivedEndEquiv_apply (P : FiniteSemiFree D n) (f : zeroEnd P) :
    resolutionActualDerivedEndEquiv P f = (toDerived (dgAlgebra D)).map (zeroStrictMap P f) := by
  let e := (derivedEquivalenceInverseFactors (dgAlgebra D)).app (vectorModule P)
  change e.inv ≫
      (derivedEquivalence (dgAlgebra D)).inverse.map
        ((strictToHomotopyDerived (dgAlgebra D)).map (zeroStrictMap P f)) ≫ e.hom = _
  have hn := (derivedEquivalenceInverseFactors (dgAlgebra D)).hom.naturality (zeroStrictMap P f)
  change (derivedEquivalence (dgAlgebra D)).inverse.map
      ((strictToHomotopyDerived (dgAlgebra D)).map (zeroStrictMap P f)) ≫ e.hom =
    e.hom ≫ (toDerived (dgAlgebra D)).map (zeroStrictMap P f) at hn
  rw [hn, Iso.inv_hom_id_assoc]

end

noncomputable section
variable (k : Type) [Field k]

def koszulRightScalarDerivedEquiv1 :
    Truncated k 3 ≃ₐ[k] End ((toDerived (dgAlgebra (data1 k))).obj
      (InternalBimodule.toLeftModule (koszulBimodule1 k))) :=
  (zeroEndPresentation1 k).trans (resolutionActualDerivedEndEquiv (semiFree1 k))

def koszulRightScalarDerivedEquiv2 :
    Truncated k 4 ≃ₐ[k] End ((toDerived (dgAlgebra (data2 k))).obj
      (InternalBimodule.toLeftModule (koszulBimodule2 k))) :=
  (zeroEndPresentation2 k).trans (resolutionActualDerivedEndEquiv (semiFree2 k))

theorem koszulRightScalarDerivedEquiv1_apply (s : Truncated k 3) :
    koszulRightScalarDerivedEquiv1 k s =
      (toDerived (dgAlgebra (data1 k))).map (rightScalarModuleMap (koszulBimodule1 k) s) := by
  change resolutionActualDerivedEndEquiv (semiFree1 k) ((zeroEndPresentation1 k) s) =
    (toDerived (dgAlgebra (data1 k))).map (rightScalarModuleMap
      (resolutionBimodule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom) s)
  rw [resolution_rightScalar_strictMap]
  exact resolutionActualDerivedEndEquiv_apply (semiFree1 k) ((zeroEndPresentation1 k) s)

theorem koszulRightScalarDerivedEquiv2_apply (s : Truncated k 4) :
    koszulRightScalarDerivedEquiv2 k s =
      (toDerived (dgAlgebra (data2 k))).map (rightScalarModuleMap (koszulBimodule2 k) s) := by
  change resolutionActualDerivedEndEquiv (semiFree2 k) ((zeroEndPresentation2 k) s) =
    (toDerived (dgAlgebra (data2 k))).map (rightScalarModuleMap
      (resolutionBimodule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom) s)
  rw [resolution_rightScalar_strictMap]
  exact resolutionActualDerivedEndEquiv_apply (semiFree2 k) ((zeroEndPresentation2 k) s)

end
end MaoLuExtKernelGraphs

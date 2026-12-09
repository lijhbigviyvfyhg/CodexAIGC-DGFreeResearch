import MaoLuBimoduleNormalForms.ShiftEndomorphismGraphs
import MaoLuRightActions.EndomGraphRigidity
import MaoLuRightActions.EndomGraphComposition
import MaoLuCentralBimod.ElementTensor

namespace MaoLuLocalPicard
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuRightActions MaoLuCentralBimod MaoLuTwistFaithful MaoLuQuasiIsoPicard MaoLuDPicTwists
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem tensor_right_element_zero
    (M N : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S)
    (hN : (rightElementAction _ _ (constantElement (R := R) s)).app N=0) :
    (rightElementAction _ _ (constantElement (R := R) s)).app (M.tensorBimod N)=0 := by
  apply coequalizer.hom_ext
  rw [tensor_right_element M N, hN]
  simp

def identityGraphIso : graph (constantAlgebraMap (AlgHom.id R S))≅Bimod.regular (constantAlgebra (R := R) S) := by
  rw [constantAlgebraMap_id]
  exact graphIdIso _

/-- Actual derived bimodule isomorphisms preserve the right scalar action
on cohomology. The regular bimodule therefore has no nonzero annihilator. -/
theorem right_scalar_zero_of_derived_regular_iso
    (M : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S)
    (e : (toDerivedBimodule _ _).obj M≅(toDerivedBimodule _ _).obj (Bimod.regular (constantAlgebra (R := R) S)))
    (hM : (rightElementAction _ _ (constantElement (R := R) s)).app M=0) : s=0 := by
  let A := constantAlgebra (R := R) S
  let G := graph (constantAlgebraMap (AlgHom.id R S))
  let f := e≪≫(toDerivedBimodule A A).mapIso (identityGraphIso (R := R) (S := S)).symm
  let H := cohomologyIsoOfDerivedIso A A 0 f
  let τ := rightCohomologyAction A A 0 (constantElement (R := R) s)
  have hzero : τ.app M=0 := by
    change homologyMap ((rightElementAction _ _ (constantElement (R := R) s)).app M) 0=0
    rw [hM,homologyMap_zero]
  have hn := cohomologyIso_intertwines A A 0 τ f
  have hz : τ.app G=0 := by
    apply (cancel_epi H.hom).1
    rw [CategoryTheory.Limits.comp_zero]
    exact ((congrArg (fun t => t≫H.hom) hzero).symm.trans hn).symm.trans zero_comp
  let x := (MaoLuRightActions.graphHomologyIso (AlgHom.id R S)).inv 1
  have hx := MaoLuRightActions.graphHomology_right (AlgHom.id R S) s x
  change (MaoLuRightActions.graphHomologyIso (AlgHom.id R S)).hom ((τ.app G) x)=_ at hx
  rw [hz] at hx
  have he : (MaoLuRightActions.graphHomologyIso (AlgHom.id R S)).hom x=1 :=
    moduleIso_hom_inv_apply _ 1
  change (MaoLuRightActions.graphHomologyIso (AlgHom.id R S)).hom 0=
    (MaoLuRightActions.graphHomologyIso (AlgHom.id R S)).hom x*s at hx
  rw [he,map_zero,one_mul] at hx
  exact hx.symm

end
end MaoLuLocalPicard

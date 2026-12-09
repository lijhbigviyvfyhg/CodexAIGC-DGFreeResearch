import MaoLuRightActions.RightScalarBase
import MaoLuRightActions.RankOneAlgebraAction
import MaoLuRightActions.StrictScalarRing
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem ordinary_homologyMap_smul {K L : CochainComplex (ModuleCat.{0} S) ℤ} (f : K⟶L) (s : S) (p : ℤ) :
    homologyMap (s • f) p=s • homologyMap f p := by
  change ShortComplex.homologyMap ((shortComplexFunctor (ModuleCat S) (ComplexShape.up ℤ) p).map (s • f))=
    s • ShortComplex.homologyMap ((shortComplexFunctor (ModuleCat S) (ComplexShape.up ℤ) p).map f)
  have h : (shortComplexFunctor (ModuleCat S) (ComplexShape.up ℤ) p).map (s • f)=
      s • (shortComplexFunctor (ModuleCat S) (ComplexShape.up ℤ) p).map f := by
    ext <;> rfl
  rw [h,ShortComplex.homologyMap_smul]

def ordinaryRightScalarRingHom (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) :
    S→+*End (ordinaryComplex ((forgetRightAction _ _).obj P)) := by
  letI : (toOrdinary (R := R) (S := S)).Additive := Functor.additive_of_preserves_binary_products _
  exact (functorEndRingHom toOrdinary ((forgetRightAction _ _).obj P)).comp (strictRightScalarRingHom P)

theorem ordinaryRightScalar_base (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (r : R) :
    ordinaryRightScalarRingHom P (algebraMap R S r)=
      (algebraMap R S r) • 𝟙 (ordinaryComplex ((forgetRightAction _ _).obj P)) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  let x : P.X.X q := m
  have h := congrArg (fun f => f.hom.f q x) (rightScalarLeftMap_algebraMap P r)
  change (rightScalarLeftMap P (algebraMap R S r)).hom.f q x=r • x at h
  change (rightScalarLeftMap P (algebraMap R S r)).hom.f q x=
    scalarLinear ((forgetRightAction _ _).obj P) q (algebraMap R S r) x
  rw [scalarLinear_algebraMap]
  exact h

def cohomologyRightScalarRingHom (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (p : ℤ) :
    S→+*Module.End S ((ordinaryComplex ((forgetRightAction _ _).obj P)).homology p) :=
  (ModuleCat.endRingEquiv (R := S) ((ordinaryComplex ((forgetRightAction _ _).obj P)).homology p)).toRingHom.comp
    ((functorEndRingHom (homologyFunctor (ModuleCat S) (ComplexShape.up ℤ) p)
      (ordinaryComplex ((forgetRightAction _ _).obj P))).comp (ordinaryRightScalarRingHom P))

theorem cohomologyRightScalar_base (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (p : ℤ) (r : R) :
    cohomologyRightScalarRingHom P p (algebraMap R S r)=
      (Module.toModuleEnd S ((ordinaryComplex ((forgetRightAction _ _).obj P)).homology p)) (algebraMap R S r) := by
  change (homologyMap (ordinaryRightScalarRingHom P (algebraMap R S r)) p).hom=_
  rw [ordinaryRightScalar_base,ordinary_homologyMap_smul,homologyMap_id]
  apply LinearMap.ext
  intro z
  rfl

/-- A true right action on actual cohomology, transported along an actual
rank-one left-cohomology identification, determines a base-algebra endomorphism. -/
def rightCohomologyAlgEnd (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (p : ℤ)
    (e : ((ordinaryComplex ((forgetRightAction _ _).obj P)).homology p)≃ₗ[S]S) : S→ₐ[R]S :=
  rankOneActionAlgHom (cohomologyRightScalarRingHom P p) e (cohomologyRightScalar_base P p)

theorem rightCohomologyAlgEnd_intertwines (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (p : ℤ)
    (e : ((ordinaryComplex ((forgetRightAction _ _).obj P)).homology p)≃ₗ[S]S) (s : S)
    (z : (ordinaryComplex ((forgetRightAction _ _).obj P)).homology p) :
    e (cohomologyRightScalarRingHom P p s z)=rightCohomologyAlgEnd P p e s*e z :=
  rankOneActionAlgHom_intertwines _ _ _ _ _

end
end MaoLuRightActions

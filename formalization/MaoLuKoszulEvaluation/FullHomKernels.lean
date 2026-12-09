import MaoLuKoszulEvaluation.DPicHomComparison
import MaoLuKoszulEvaluation.Support.NativeBimoduleTensorHomAdjunction

namespace MaoLuKoszulEvaluation
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuBimoduleBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B C : DGAlgebra.Algebra R}

/-- The strict Hom object retains the action coming from the source and the
additional right action coming from the target. -/
def fullHomObject (P : Bimod B A) (N : Bimod B C) : Bimod A C :=
  (bimoduleHomDGFunctor P).bimoduleObj N

theorem fullHomObject_left (P : Bimod B A) (N : Bimod B C) :
    InternalBimodule.toLeftModule (fullHomObject P N) =
      (bimoduleHomModuleFunctor P).obj (InternalBimodule.toLeftModule N) := rfl

theorem fullHomMap_quasiIso (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    {M N : Bimod B C} (f : M ⟶ N) (hf : bimoduleQuasiIsomorphisms B C f) :
    bimoduleQuasiIsomorphisms A C ((bimoduleHomDGFunctor P).bimoduleMap f) := by
  change QuasiIso ((bimoduleHomDGFunctor P).bimoduleMap f).hom
  have h := homModuleMap_quasiIso_of_projective P hP (bimoduleLeftMap f) hf
  rw [← nativeBimoduleHom_leftMap] at h
  exact h

def fullHomStrictToDerived (P : Bimod B A) (C : DGAlgebra.Algebra R) :
    Bimod B C ⥤ DerivedBimodule A C :=
  (bimoduleHomDGFunctor P).bimoduleFunctor C ⋙ toDerivedBimodule A C

theorem fullHomStrictToDerived_inverts (P : Bimod B A) (C : DGAlgebra.Algebra R)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) :
    (bimoduleQuasiIsomorphisms B C).IsInvertedBy (fullHomStrictToDerived P C) := by
  intro M N f hf
  exact Localization.inverts (toDerivedBimodule A C) (bimoduleQuasiIsomorphisms A C)
    _ (fullHomMap_quasiIso P hP f hf)

/-- Derived Hom in the target variable, in the actual localization of full
bimodules. A proved K-projective source justifies strict computation. -/
def fullHomFunctor (P : Bimod B A) (C : DGAlgebra.Algebra R)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) :
    DerivedBimodule B C ⥤ DerivedBimodule A C :=
  Localization.lift (fullHomStrictToDerived P C) (fullHomStrictToDerived_inverts P C hP)
    (toDerivedBimodule B C)

def fullHomFunctorFactors (P : Bimod B A) (C : DGAlgebra.Algebra R)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) :
    toDerivedBimodule B C ⋙ fullHomFunctor P C hP ≅ fullHomStrictToDerived P C :=
  Localization.fac (fullHomStrictToDerived P C) (fullHomStrictToDerived_inverts P C hP)
    (toDerivedBimodule B C)

end

noncomputable section
variable {k : Type} [Field k] {A E : DGAlgebra.Algebra k}

def dpicHomKernel (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A)
    (P : Bimod A E) : Bimod A E :=
  fullHomObject (dpicResolvingRepresentative A x) P

/-- The equality only forgets the already constructed right action. It does
not promote a one-sided isomorphism to a bimodule isomorphism. -/
def dpicHomKernelUnderlyingInverseIso (A : DGAlgebra.Algebra k)
    (x : MaoLuDerivedTensor.DPic A) (P : Bimod A E) :
    (toDerived A).obj (InternalBimodule.toLeftModule (dpicHomKernel A x P)) ≅
      (MaoLuTiltingAction.dpicModuleEquivalence A x).inverse.obj
        ((toDerived A).obj (InternalBimodule.toLeftModule P)) :=
  (dpicResolvingStrictHomInverseIso A x).app (InternalBimodule.toLeftModule P)

def dpicExtKernel (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A)
    (P : Bimod A E) : Bimod E E :=
  fullHomObject P (dpicHomKernel A x P)

end
end MaoLuKoszulEvaluation

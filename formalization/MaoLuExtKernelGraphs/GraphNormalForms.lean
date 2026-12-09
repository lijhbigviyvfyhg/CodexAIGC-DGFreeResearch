import MaoLuFullEvaluation

namespace MaoLuExtKernelGraphs
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuRightActions
open MaoLuKoszulDual MaoLuBimoduleNormalForms MaoLuConstantModules
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Nontrivial S] [Algebra k S]

/-- Left rank one is used only to construct the canonical full two-sided
truncation model. Its right algebra endomorphism is retained explicitly. -/
def rankOneModelOfRegularShift
    (P : Bimod (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)) (n : ℤ)
    (e : (toDerived (constantAlgebra (R := k) S)).obj (InternalBimodule.toLeftModule P) ≅
      ((toDerived (constantAlgebra (R := k) S)).obj (regularModule (constantAlgebra (R := k) S)))⟦-n⟧) :
    RankOneBimoduleModel ((toDerivedBimodule _ _).obj P) :=
  rankOneBimoduleModelOfCohomology P n
    (regularShift_cohomology_concentrated (InternalBimodule.toLeftModule P) n e)
    (regularShift_cohomologyIso (InternalBimodule.toLeftModule P) n e).toLinearEquiv

def regularShiftRightEndomorphism
    (P : Bimod (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)) (n : ℤ)
    (e : (toDerived (constantAlgebra (R := k) S)).obj (InternalBimodule.toLeftModule P) ≅
      ((toDerived (constantAlgebra (R := k) S)).obj (regularModule (constantAlgebra (R := k) S)))⟦-n⟧) :
    S →ₐ[k] S :=
  (rankOneModelOfRegularShift P n e).endomorphism

def regularShiftFullTwistedStalkIso
    (P : Bimod (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)) (n : ℤ)
    (e : (toDerived (constantAlgebra (R := k) S)).obj (InternalBimodule.toLeftModule P) ≅
      ((toDerived (constantAlgebra (R := k) S)).obj (regularModule (constantAlgebra (R := k) S)))⟦-n⟧) :
    (toDerivedBimodule _ _).obj P ≅
      (toDerivedBimodule _ _).obj (twistedStalk n (regularShiftRightEndomorphism P n e)) :=
  (rankOneModelOfRegularShift P n e).derivedTwistedStalkIso

def regularShiftFullEndomorphismGraphIso
    (P : Bimod (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)) (n : ℤ)
    (e : (toDerived (constantAlgebra (R := k) S)).obj (InternalBimodule.toLeftModule P) ≅
      ((toDerived (constantAlgebra (R := k) S)).obj (regularModule (constantAlgebra (R := k) S)))⟦-n⟧) :
    (toDerivedBimodule _ _).obj P ≅
      (toDerivedBimodule _ _).obj (MaoLuCentralBimod.centralShift (-n)) ⊗
        (toDerivedBimodule _ _).obj (MaoLuQuasiIsoPicard.graph
          (constantAlgebraMap (regularShiftRightEndomorphism P n e))) :=
  regularShiftFullTwistedStalkIso P n e ≪≫
    twistedStalkDerivedShiftGraphIso n (regularShiftRightEndomorphism P n e)

end
end MaoLuExtKernelGraphs

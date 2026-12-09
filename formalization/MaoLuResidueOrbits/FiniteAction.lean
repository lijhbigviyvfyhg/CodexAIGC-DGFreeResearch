import MaoLuTensorAction

namespace MaoLuResidueOrbits
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuFiniteCohomology
open MaoLuFiniteHom MaoLuTiltingAction MaoLuKoszulRestricted MaoLuKoszulPerfect
noncomputable section
variable {k : Type} [Field k]

def dpicFiniteRestriction (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A) :
    (finiteCohomology A).FullSubcategory ≌ (finiteCohomology A).FullSubcategory :=
  finiteCohomologyLinearRestriction A A (dpicModuleEquivalence A x)

def dpicFiniteRestrictionForwardComparison (A : DGAlgebra.Algebra k)
    (x : MaoLuDerivedTensor.DPic A) :
    (dpicFiniteRestriction A x).functor ⋙ (finiteCohomology A).ι ≅
      (finiteCohomology A).ι ⋙ (dpicModuleEquivalence A x).functor :=
  finiteCohomologyLinearRestrictionForwardComparison A A (dpicModuleEquivalence A x)

def dpicFiniteRestrictionInverseComparison (A : DGAlgebra.Algebra k)
    (x : MaoLuDerivedTensor.DPic A) :
    (dpicFiniteRestriction A x).inverse ⋙ (finiteCohomology A).ι ≅
      (finiteCohomology A).ι ⋙ (dpicModuleEquivalence A x).inverse :=
  finiteCohomologyLinearRestrictionInverseComparison A A (dpicModuleEquivalence A x)

variable (k)

/-- The actual DPic module action induces this perfect-Ext equivalence through
the two fixed Koszul Hom functors and the proved finite-cohomology restriction. -/
def dpicPerfectExtEquivalence1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    (perfectObjects (MaoLuKoszulDual.constantAlgebra (R := k) (Truncated k 3))).FullSubcategory ≌
      (perfectObjects (MaoLuKoszulDual.constantAlgebra (R := k) (Truncated k 3))).FullSubcategory :=
  (koszulFiniteCohomologyPerfectEquivalence1 k).symm.trans
    ((dpicFiniteRestriction (dgAlgebra (data1 k)) x).op.trans
      (koszulFiniteCohomologyPerfectEquivalence1 k))

def dpicPerfectExtEquivalence2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    (perfectObjects (MaoLuKoszulDual.constantAlgebra (R := k) (Truncated k 4))).FullSubcategory ≌
      (perfectObjects (MaoLuKoszulDual.constantAlgebra (R := k) (Truncated k 4))).FullSubcategory :=
  (koszulFiniteCohomologyPerfectEquivalence2 k).symm.trans
    ((dpicFiniteRestriction (dgAlgebra (data2 k)) x).op.trans
      (koszulFiniteCohomologyPerfectEquivalence2 k))

end
end MaoLuResidueOrbits

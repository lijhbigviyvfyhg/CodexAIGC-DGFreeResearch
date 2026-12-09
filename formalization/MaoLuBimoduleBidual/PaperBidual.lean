import MaoLuBimoduleBidual.BimoduleEvaluation
import MaoLuBimoduleBidual.ResolvingModels

namespace MaoLuBimoduleBidual
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDG MaoLuExt
open MaoLuKoszulBimodules MaoLuKoszulAdjunction MaoLuKoszulBidual
noncomputable section
variable (k : Type) [Field k]

def originalCompactBimoduleBidualIso1 (C : DGAlgebra.Algebra k)
    (P : Bimod (dgAlgebra (data1 k)) C)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hcompact : MaoLuCompact.IsCompact.{1,1,0}
      ((toDerived (dgAlgebra (data1 k))).obj (InternalBimodule.toLeftModule P))) :
    (toDerivedBimodule (dgAlgebra (data1 k)) C).obj P ≅
      (toDerivedBimodule (dgAlgebra (data1 k)) C).obj
        ((doubleBimoduleFunctor (koszulBimodule1 k) C).obj P) :=
  canonicalDerivedBimoduleEvaluationIso (koszulBimodule1 k)
    (canonicalBidualRegular1_quasiIso k) P hP hcompact

/-- Every actual DPic element has the constructed resolving bimodule model.
Its canonical full-bimodule bidual map is a quasi-isomorphism. -/
theorem originalDPicBidualMap1_quasiIso
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    bimoduleQuasiIsomorphisms (dgAlgebra (data1 k)) (dgAlgebra (data1 k))
      (canonicalBimoduleEvaluation (koszulBimodule1 k)
        (dpicResolvingRepresentative (dgAlgebra (data1 k)) x)) :=
  canonicalBimoduleEvaluation_quasiIso (koszulBimodule1 k)
    (canonicalBidualRegular1_quasiIso k) _
    (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

/-- This is an actual isomorphism in the derived category of A_i--A_i bimodules,
with both actions retained and no supplied finite/projective model hypothesis. -/
def originalDPicBidualIso1
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    (toDerivedBimodule (dgAlgebra (data1 k)) (dgAlgebra (data1 k))).obj
      (dpicResolvingRepresentative (dgAlgebra (data1 k)) x) ≅
    (toDerivedBimodule (dgAlgebra (data1 k)) (dgAlgebra (data1 k))).obj
      ((doubleBimoduleFunctor (koszulBimodule1 k) (dgAlgebra (data1 k))).obj
        (dpicResolvingRepresentative (dgAlgebra (data1 k)) x)) :=
  originalCompactBimoduleBidualIso1 k _ _
    (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

theorem originalDPicBidual_class1
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    toSkeleton ((toDerivedBimodule (dgAlgebra (data1 k)) (dgAlgebra (data1 k))).obj
      ((doubleBimoduleFunctor (koszulBimodule1 k) (dgAlgebra (data1 k))).obj
        (dpicResolvingRepresentative (dgAlgebra (data1 k)) x))) = x.val :=
  (toSkeleton_eq_toSkeleton_iff.mpr ⟨(originalDPicBidualIso1 k x).symm⟩).trans
    (dpicResolvingRepresentative_class _ x)

def originalCompactBimoduleBidualIso2 (C : DGAlgebra.Algebra k)
    (P : Bimod (dgAlgebra (data2 k)) C)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hcompact : MaoLuCompact.IsCompact.{1,1,0}
      ((toDerived (dgAlgebra (data2 k))).obj (InternalBimodule.toLeftModule P))) :
    (toDerivedBimodule (dgAlgebra (data2 k)) C).obj P ≅
      (toDerivedBimodule (dgAlgebra (data2 k)) C).obj
        ((doubleBimoduleFunctor (koszulBimodule2 k) C).obj P) :=
  canonicalDerivedBimoduleEvaluationIso (koszulBimodule2 k)
    (canonicalBidualRegular2_quasiIso k) P hP hcompact

/-- Every actual DPic element has the constructed resolving bimodule model.
Its canonical full-bimodule bidual map is a quasi-isomorphism. -/
theorem originalDPicBidualMap2_quasiIso
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    bimoduleQuasiIsomorphisms (dgAlgebra (data2 k)) (dgAlgebra (data2 k))
      (canonicalBimoduleEvaluation (koszulBimodule2 k)
        (dpicResolvingRepresentative (dgAlgebra (data2 k)) x)) :=
  canonicalBimoduleEvaluation_quasiIso (koszulBimodule2 k)
    (canonicalBidualRegular2_quasiIso k) _
    (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

/-- This is an actual isomorphism in the derived category of A_i--A_i bimodules,
with both actions retained and no supplied finite/projective model hypothesis. -/
def originalDPicBidualIso2
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    (toDerivedBimodule (dgAlgebra (data2 k)) (dgAlgebra (data2 k))).obj
      (dpicResolvingRepresentative (dgAlgebra (data2 k)) x) ≅
    (toDerivedBimodule (dgAlgebra (data2 k)) (dgAlgebra (data2 k))).obj
      ((doubleBimoduleFunctor (koszulBimodule2 k) (dgAlgebra (data2 k))).obj
        (dpicResolvingRepresentative (dgAlgebra (data2 k)) x)) :=
  originalCompactBimoduleBidualIso2 k _ _
    (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

theorem originalDPicBidual_class2
    (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    toSkeleton ((toDerivedBimodule (dgAlgebra (data2 k)) (dgAlgebra (data2 k))).obj
      ((doubleBimoduleFunctor (koszulBimodule2 k) (dgAlgebra (data2 k))).obj
        (dpicResolvingRepresentative (dgAlgebra (data2 k)) x))) = x.val :=
  (toSkeleton_eq_toSkeleton_iff.mpr ⟨(originalDPicBidualIso2 k x).symm⟩).trans
    (dpicResolvingRepresentative_class _ x)

end
end MaoLuBimoduleBidual

import MaoLuDPicTwists.ConstantAutomorphisms

namespace MaoLuDPicTwists
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLu41 MaoLuInvariants MaoLuDerivedTensor MaoLuQuasiIsoPicard
noncomputable section
variable (k : Type) [Field k]

def matrixTwist1 : G1 k →* DPic (constantAlgebra (R := k) (Truncated k 3)) :=
  (algebraAutPicard k (Truncated k 3)).comp (truncatedAut1 k).toMonoidHom

def matrixTwist2 : G2 k →* DPic (constantAlgebra (R := k) (Truncated k 4)) :=
  (algebraAutPicard k (Truncated k 4)).comp (truncatedAut2 k).toMonoidHom

theorem matrixTwist1_class (g : G1 k) :
    (matrixTwist1 k g).val=toSkeleton
      ((MaoLuBimod.toDerivedBimodule (constantAlgebra (R := k) (Truncated k 3))
        (constantAlgebra (R := k) (Truncated k 3))).obj
          (graph (constantAlgebraIso (truncatedAut1 k g)).hom)) :=
  dgAutPicard_class _ _

theorem matrixTwist2_class (g : G2 k) :
    (matrixTwist2 k g).val=toSkeleton
      ((MaoLuBimod.toDerivedBimodule (constantAlgebra (R := k) (Truncated k 4))
        (constantAlgebra (R := k) (Truncated k 4))).obj
          (graph (constantAlgebraIso (truncatedAut2 k g)).hom)) :=
  dgAutPicard_class _ _

def endMatrixTwist1 : G1 k →* DPic (endDG1 k) :=
  (endDPicModel1 k).symm.toMonoidHom.comp (matrixTwist1 k)

def endMatrixTwist2 : G2 k →* DPic (endDG2 k) :=
  (endDPicModel2 k).symm.toMonoidHom.comp (matrixTwist2 k)

theorem endMatrixTwist1_model (g : G1 k) :
    endDPicModel1 k (endMatrixTwist1 k g)=matrixTwist1 k g :=
  (endDPicModel1 k).apply_symm_apply _

theorem endMatrixTwist2_model (g : G2 k) :
    endDPicModel2 k (endMatrixTwist2 k g)=matrixTwist2 k g :=
  (endDPicModel2 k).apply_symm_apply _

end
end MaoLuDPicTwists

import MaoLuLocalPicard.EndPicardClassification
import MaoLu41.PaperInterface

namespace MaoLuLocalPicard
open DGAlgebra MaoLuKoszulDual MaoLuExt MaoLuDerivedTensor MaoLu41
noncomputable section
variable (k : Type) [Field k] [CharZero k]

theorem truncated_DPic_not_mulEquiv :
    ¬ Nonempty (DPic (constantAlgebra (R := k) (Truncated k 3))≃*
      DPic (constantAlgebra (R := k) (Truncated k 4))) :=
  not_mulEquiv_of_picardModels (truncated3DPicMatrixEquiv k).symm (truncated4DPicMatrixEquiv k).symm

theorem end_DPic_not_mulEquiv : ¬ Nonempty (DPic (endDG1 k)≃*DPic (endDG2 k)) :=
  not_mulEquiv_of_picardModels (endDPicClassification1 k) (endDPicClassification2 k)

end
end MaoLuLocalPicard

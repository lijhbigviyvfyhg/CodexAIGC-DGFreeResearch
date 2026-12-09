import MaoLuDGSupport.SignCommShift

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra
noncomputable section
variable {C : Type*} [Category C] [Preadditive C] {X Y : C}

theorem signIso_one_hom (e : X ≅ Y) : (signIso 1 e).hom = -e.hom := by
  simp only [signIso, Int.negOnePow_one, Units.neg_smul, one_smul]

end
end MaoLuKoszulExact

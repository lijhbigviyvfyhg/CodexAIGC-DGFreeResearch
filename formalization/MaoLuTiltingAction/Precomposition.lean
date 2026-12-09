import MaoLuTiltingAction.BaseModuleModel

namespace MaoLuTiltingAction
open CategoryTheory
noncomputable section
universe w v u
variable {T : Type u} [Bicategory.{w,v} T]

/-- Both genuine inverse 2-isomorphisms give an equivalence on the entire hom category. -/
def precompositionEquivalence {A B : T} (C : T) (M : A⟶B) (N : B⟶A)
    (e : M ≫ N ≅ 𝟙 A) (f : N ≫ M ≅ 𝟙 B) : (B⟶C) ≌ (A⟶C) :=
  CategoryTheory.Equivalence.mk (Bicategory.precomp C M) (Bicategory.precomp C N)
    ((Bicategory.associatorNatIsoRight N M C).symm ≪≫
      (Bicategory.precomposing B B C).mapIso f ≪≫ Bicategory.leftUnitorNatIso B C).symm
    ((Bicategory.associatorNatIsoRight M N C).symm ≪≫
      (Bicategory.precomposing A A C).mapIso e ≪≫ Bicategory.leftUnitorNatIso A C)

end
end MaoLuTiltingAction

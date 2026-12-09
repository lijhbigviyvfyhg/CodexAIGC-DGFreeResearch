import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Functor.FullyFaithful

open CategoryTheory CategoryTheory.Functor Opposite
noncomputable section
namespace MaoLuKoszulExact
variable {C D E : Type*} [Category C] [Category D] [Category E] (L : C ⥤ D)

def precompositionOppositeFull
    [((Functor.whiskeringLeft C D Eᵒᵖ).obj L).Full] :
    ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ E).obj L.op).Full where
  map_surjective := by
    intro F G τ
    let τ' : L ⋙ G.rightOp ⟶ L ⋙ F.rightOp := τ.rightOp
    obtain ⟨ν, hν⟩ := ((Functor.whiskeringLeft C D Eᵒᵖ).obj L).map_surjective τ'
    refine ⟨ν.leftOp, ?_⟩
    apply NatTrans.ext
    funext X
    exact Quiver.Hom.op_inj (NatTrans.congr_app hν X.unop)

def precompositionOppositeFaithful
    [((Functor.whiskeringLeft C D Eᵒᵖ).obj L).Faithful] :
    ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ E).obj L.op).Faithful where
  map_injective := by
    intro F G α β h
    have h' : whiskerLeft L α.rightOp = whiskerLeft L β.rightOp := by
      apply NatTrans.ext
      funext X
      exact congrArg Quiver.Hom.op (NatTrans.congr_app h (op X))
    have hαβ := ((Functor.whiskeringLeft C D Eᵒᵖ).obj L).map_injective h'
    apply NatTrans.ext
    funext X
    exact Quiver.Hom.op_inj (NatTrans.congr_app hαβ X.unop)

end MaoLuKoszulExact

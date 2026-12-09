import MaoLuFiniteHom

namespace MaoLuDerivedObstruction
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulFunctors MaoLuFiniteCohomology
noncomputable section
variable (k : Type) [Field k]

def finiteKoszulHomEquiv2 (X Y : Derived (dgAlgebra (data2 k)))
    (hX : finiteCohomology (dgAlgebra (data2 k)) X)
    (hY : finiteCohomology (dgAlgebra (data2 k)) Y) :
    (X ⟶ Y) ≃ ((koszulHomFunctor2 k).obj (Opposite.op Y) ⟶
      (koszulHomFunctor2 k).obj (Opposite.op X)) := by
  let E := koszulFiniteCohomologyPerfectEquivalence2 k
  let X' : (finiteCohomology (dgAlgebra (data2 k))).FullSubcategory := ⟨X,hX⟩
  let Y' : (finiteCohomology (dgAlgebra (data2 k))).FullSubcategory := ⟨Y,hY⟩
  let e : (Opposite.op Y' ⟶ Opposite.op X') ≃
      ((koszulHomFunctor2 k).obj (Opposite.op Y) ⟶
        (koszulHomFunctor2 k).obj (Opposite.op X)) :=
    Equiv.ofBijective E.functor.map ⟨E.functor.map_injective, E.functor.map_surjective⟩
  exact Quiver.Hom.opEquiv.trans e

theorem finiteKoszulHomEquiv2_apply (X Y : Derived (dgAlgebra (data2 k)))
    (hX : finiteCohomology (dgAlgebra (data2 k)) X)
    (hY : finiteCohomology (dgAlgebra (data2 k)) Y) (f : X ⟶ Y) :
    finiteKoszulHomEquiv2 k X Y hX hY f = (koszulHomFunctor2 k).map f.op := rfl

def finiteKoszulEndRingEquiv2 (X : Derived (dgAlgebra (data2 k)))
    (hX : finiteCohomology (dgAlgebra (data2 k)) X) :
    (End X)ᵐᵒᵖ ≃+* End ((koszulHomFunctor2 k).obj (Opposite.op X)) :=
  RingEquiv.ofBijective ({
    toFun := fun f => (koszulHomFunctor2 k).map f.unop.op
    map_zero' := (koszulHomFunctor2 k).map_zero _ _
    map_one' := (koszulHomFunctor2 k).map_id _
    map_add' := fun f g => by
      change (koszulHomFunctor2 k).map (f.unop + g.unop).op = _
      rw [op_add, Functor.map_add]
    map_mul' := fun f g => by
      change (koszulHomFunctor2 k).map (f.unop ≫ g.unop).op =
        (koszulHomFunctor2 k).map g.unop.op ≫ (koszulHomFunctor2 k).map f.unop.op
      rw [op_comp, Functor.map_comp] } :
        (End X)ᵐᵒᵖ →+* End ((koszulHomFunctor2 k).obj (Opposite.op X)))
    ((finiteKoszulHomEquiv2 k X X hX hX).bijective.comp MulOpposite.unop_bijective)

end
end MaoLuDerivedObstruction

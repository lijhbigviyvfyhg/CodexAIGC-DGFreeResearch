import MaoLuTensorAction

namespace MaoLuResidueOrbits
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulFunctors MaoLuFiniteCohomology
noncomputable section
variable (k : Type) [Field k]

def finiteKoszulHomEquiv1 (X Y : Derived (dgAlgebra (data1 k)))
    (hX : finiteCohomology (dgAlgebra (data1 k)) X)
    (hY : finiteCohomology (dgAlgebra (data1 k)) Y) :
    (X ⟶ Y) ≃ ((koszulHomFunctor1 k).obj (Opposite.op Y) ⟶
      (koszulHomFunctor1 k).obj (Opposite.op X)) := by
  let E := koszulFiniteCohomologyPerfectEquivalence1 k
  let X' : (finiteCohomology (dgAlgebra (data1 k))).FullSubcategory := ⟨X,hX⟩
  let Y' : (finiteCohomology (dgAlgebra (data1 k))).FullSubcategory := ⟨Y,hY⟩
  let e : (Opposite.op Y' ⟶ Opposite.op X') ≃
      ((koszulHomFunctor1 k).obj (Opposite.op Y) ⟶
        (koszulHomFunctor1 k).obj (Opposite.op X)) :=
    Equiv.ofBijective E.functor.map ⟨E.functor.map_injective, E.functor.map_surjective⟩
  exact Quiver.Hom.opEquiv.trans e

theorem finiteKoszulHomEquiv1_apply (X Y : Derived (dgAlgebra (data1 k)))
    (hX : finiteCohomology (dgAlgebra (data1 k)) X)
    (hY : finiteCohomology (dgAlgebra (data1 k)) Y) (f : X ⟶ Y) :
    finiteKoszulHomEquiv1 k X Y hX hY f = (koszulHomFunctor1 k).map f.op := rfl

def finiteKoszulEndRingEquiv1 (X : Derived (dgAlgebra (data1 k)))
    (hX : finiteCohomology (dgAlgebra (data1 k)) X) :
    (End X)ᵐᵒᵖ ≃+* End ((koszulHomFunctor1 k).obj (Opposite.op X)) :=
  RingEquiv.ofBijective ({
    toFun := fun f => (koszulHomFunctor1 k).map f.unop.op
    map_zero' := (koszulHomFunctor1 k).map_zero _ _
    map_one' := (koszulHomFunctor1 k).map_id _
    map_add' := fun f g => by
      change (koszulHomFunctor1 k).map (f.unop + g.unop).op = _
      rw [op_add, Functor.map_add]
    map_mul' := fun f g => by
      change (koszulHomFunctor1 k).map (f.unop ≫ g.unop).op =
        (koszulHomFunctor1 k).map g.unop.op ≫ (koszulHomFunctor1 k).map f.unop.op
      rw [op_comp, Functor.map_comp] } :
        (End X)ᵐᵒᵖ →+* End ((koszulHomFunctor1 k).obj (Opposite.op X)))
    ((finiteKoszulHomEquiv1 k X X hX hX).bijective.comp MulOpposite.unop_bijective)

end
end MaoLuResidueOrbits

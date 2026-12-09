import MaoLuKoszulAdjunction.HomotopyFunctor

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def homotopyHomAdjunction (M : Bimod A B) :
    (homOpHomotopyFunctor M).rightOp ⊣ reverseHomotopyFunctor M where
  unit := homotopyHomUnit M
  counit := homotopyHomCounit M
  left_triangle_components N := by
    rcases N with ⟨N⟩
    apply Quiver.Hom.unop_inj
    change (toModuleHomotopy (opposite B)).map (counterUnit M (homOpGradedAction M N).toModule) ≫
      (toModuleHomotopy (opposite B)).map (homOpPrecomp M (bidualEvaluation M N)) = 𝟙 _
    rw [← Functor.map_comp,homLeftTriangle,(toModuleHomotopy (opposite B)).map_id]
  right_triangle_components L := by
    change (toModuleHomotopy A).map
        (bidualEvaluation M ((strictReverseHomFunctor M).obj (Opposite.op L.unop.as))) ≫
      (toModuleHomotopy A).map ((strictReverseHomFunctor M).map (counterUnit M L.unop.as).op) = 𝟙 _
    rw [← Functor.map_comp,homRightTriangle,(toModuleHomotopy A).map_id]

end
end MaoLuKoszulAdjunction

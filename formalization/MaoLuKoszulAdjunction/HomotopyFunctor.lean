import MaoLuKoszulAdjunction.StrictAdjunction
import MaoLuScalarSupport.ModuleRestrictionHomotopy

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def reverseHomotopyFunctor (M : Bimod A B) :
    (ModuleHomotopyCategory (opposite B))ᵒᵖ ⥤ ModuleHomotopyCategory A :=
  homOpHomotopyFunctor (oppositeBimodule M) ⋙ restrictScalarsHomotopy (oppositeInvolution A).inv

theorem reverseHomotopyFunctor_obj (M : Bimod A B) (L : LeftModule (opposite B)) :
    (reverseHomotopyFunctor M).obj (Opposite.op ((toModuleHomotopy (opposite B)).obj L)) =
      (toModuleHomotopy A).obj ((strictReverseHomFunctor M).obj (Opposite.op L)) := rfl

theorem reverseHomotopyFunctor_map (M : Bimod A B)
    {L L' : LeftModule (opposite B)} (f : L' ⟶ L) :
    (reverseHomotopyFunctor M).map ((toModuleHomotopy (opposite B)).map f).op =
      (toModuleHomotopy A).map ((strictReverseHomFunctor M).map f.op) := rfl

def homotopyHomUnit (M : Bimod A B) :
    𝟭 (ModuleHomotopyCategory A) ⟶
      (homOpHomotopyFunctor M).rightOp ⋙ reverseHomotopyFunctor M where
  app N := (toModuleHomotopy A).map (bidualEvaluation M N.as)
  naturality N N' f := by
    obtain ⟨f,rfl⟩ := (toModuleHomotopy A).map_surjective
      (f : (toModuleHomotopy A).obj N.as ⟶ (toModuleHomotopy A).obj N'.as)
    change (toModuleHomotopy A).map f ≫ (toModuleHomotopy A).map (bidualEvaluation M N'.as) =
      (toModuleHomotopy A).map (bidualEvaluation M N.as) ≫
        (toModuleHomotopy A).map ((strictDoubleHomFunctor M).map f)
    rw [← Functor.map_comp,← Functor.map_comp,bidualEvaluation_naturality]

def homotopyHomCounit (M : Bimod A B) :
    reverseHomotopyFunctor M ⋙ (homOpHomotopyFunctor M).rightOp ⟶
      𝟭 ((ModuleHomotopyCategory (opposite B))ᵒᵖ) where
  app L := ((toModuleHomotopy (opposite B)).map (counterUnit M L.unop.as)).op
  naturality L L' f := by
    have hf := (toModuleHomotopy (opposite B)).map_surjective
      (f.unop : (toModuleHomotopy (opposite B)).obj L'.unop.as ⟶
        (toModuleHomotopy (opposite B)).obj L.unop.as)
    obtain ⟨g,hg⟩ := hf
    have he : ((toModuleHomotopy (opposite B)).map g).op = f := by
      apply Quiver.Hom.unop_inj
      exact hg
    rw [← he]
    apply Quiver.Hom.unop_inj
    change (toModuleHomotopy (opposite B)).map (counterUnit M L'.unop.as) ≫
        (toModuleHomotopy (opposite B)).map (homOpPrecomp M ((strictReverseHomFunctor M).map g.op)) =
      (toModuleHomotopy (opposite B)).map g ≫
        (toModuleHomotopy (opposite B)).map (counterUnit M L.unop.as)
    rw [← Functor.map_comp,← Functor.map_comp,← counterUnit_naturality]

end
end MaoLuKoszulAdjunction

import MaoLuKoszulFunctors.DerivedFunctor
import Mathlib.CategoryTheory.Adjunction.Basic

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] (A : DGAlgebra.Algebra R)

def projectiveDerivedEmbedding : Derived A ⥤ ModuleHomotopyCategory A :=
  (kProjectiveStrictDerivedEquivalenceAll A).inverse ⋙ (homotopyKProjective A).ι

def projectiveHomStrictDerivedEquiv (N : KProjectiveCategory A) (M : ModuleHomotopyCategory A) :
    (N.obj ⟶ M) ≃
      ((kProjectiveStrictDerivedEquivalenceAll A).functor.obj N ⟶
        (homotopyToStrictDerived A).obj M) :=
  (homotopyKProjectiveDerivedHomEquiv A N.property).toEquiv.trans
    (derivedEquivalence A).symm.fullyFaithfulFunctor.homEquiv

theorem projectiveHomStrictDerivedEquiv_apply (N : KProjectiveCategory A)
    (M : ModuleHomotopyCategory A) (f : N.obj ⟶ M) :
    projectiveHomStrictDerivedEquiv A N M f = (homotopyToStrictDerived A).map f := rfl

def projectiveDerivedEmbeddingHomEquiv (X : Derived A) (M : ModuleHomotopyCategory A) :
    ((projectiveDerivedEmbedding A).obj X ⟶ M) ≃
      (X ⟶ (homotopyToStrictDerived A).obj M) :=
  (projectiveHomStrictDerivedEquiv A ((kProjectiveStrictDerivedEquivalenceAll A).inverse.obj X) M).trans
    (Iso.homCongr ((kProjectiveStrictDerivedEquivalenceAll A).counitIso.app X) (Iso.refl _))

theorem projectiveDerivedEmbeddingHomEquiv_apply (X : Derived A) (M : ModuleHomotopyCategory A)
    (f : (projectiveDerivedEmbedding A).obj X ⟶ M) :
    projectiveDerivedEmbeddingHomEquiv A X M f =
      ((kProjectiveStrictDerivedEquivalenceAll A).counitIso.app X).inv ≫
        (homotopyToStrictDerived A).map f := by
  change _ ≫ (homotopyToStrictDerived A).map f ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem projectiveDerivedEmbeddingHomEquiv_naturality_left {X X' : Derived A}
    (M : ModuleHomotopyCategory A) (f : X' ⟶ X)
    (g : (projectiveDerivedEmbedding A).obj X ⟶ M) :
    projectiveDerivedEmbeddingHomEquiv A X' M ((projectiveDerivedEmbedding A).map f ≫ g) =
      f ≫ projectiveDerivedEmbeddingHomEquiv A X M g := by
  have he := (kProjectiveStrictDerivedEquivalenceAll A).counitIso.inv.naturality f
  change f ≫ ((kProjectiveStrictDerivedEquivalenceAll A).counitIso.app X).inv =
    ((kProjectiveStrictDerivedEquivalenceAll A).counitIso.app X').inv ≫
      (homotopyToStrictDerived A).map ((projectiveDerivedEmbedding A).map f) at he
  rw [projectiveDerivedEmbeddingHomEquiv_apply,projectiveDerivedEmbeddingHomEquiv_apply,
    Functor.map_comp,← Category.assoc,← he,Category.assoc]

theorem projectiveDerivedEmbeddingHomEquiv_naturality_right (X : Derived A)
    {M M' : ModuleHomotopyCategory A} (f : (projectiveDerivedEmbedding A).obj X ⟶ M)
    (g : M ⟶ M') :
    projectiveDerivedEmbeddingHomEquiv A X M' (f ≫ g) =
      projectiveDerivedEmbeddingHomEquiv A X M f ≫ (homotopyToStrictDerived A).map g := by
  rw [projectiveDerivedEmbeddingHomEquiv_apply,projectiveDerivedEmbeddingHomEquiv_apply,
    Functor.map_comp,Category.assoc]

/-- The genuine K-projective model embeds in the homotopy category as a
left adjoint to the actual localization functor. -/
def projectiveEmbeddingAdjunction : projectiveDerivedEmbedding A ⊣ homotopyToStrictDerived A :=
  Adjunction.mkOfHomEquiv {
    homEquiv := projectiveDerivedEmbeddingHomEquiv A
    homEquiv_naturality_left_symm := by
      intro X' X M f g
      apply (projectiveDerivedEmbeddingHomEquiv A X' M).injective
      rw [Equiv.apply_symm_apply,projectiveDerivedEmbeddingHomEquiv_naturality_left,
        Equiv.apply_symm_apply]
    homEquiv_naturality_right := fun f g =>
      projectiveDerivedEmbeddingHomEquiv_naturality_right A _ f g }

end
end MaoLuKoszulAdjunction

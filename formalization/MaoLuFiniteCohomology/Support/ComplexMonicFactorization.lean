import DGAlgebra.Complexes

universe u v
open CategoryTheory HomologicalComplex Limits
noncomputable section
namespace DGAlgebra
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {ι : Type*} {c : ComplexShape ι}

def complexHomOfMonicFactorization {X Y Z : HomologicalComplex C c}
    (m : Y ⟶ Z) [∀ i, Mono (m.f i)] (h : X ⟶ Z)
    (f : ∀ i, X.X i ⟶ Y.X i) (hf : ∀ i, f i ≫ m.f i = h.f i) : X ⟶ Y where
  f := f
  comm' i j _ := by
    apply (cancel_mono (m.f j)).1
    rw [Category.assoc, ← m.comm i j, ← Category.assoc, hf i, h.comm,
      Category.assoc, hf j]

theorem complexHomOfMonicFactorization_comp {X Y Z : HomologicalComplex C c}
    (m : Y ⟶ Z) [∀ i, Mono (m.f i)] (h : X ⟶ Z)
    (f : ∀ i, X.X i ⟶ Y.X i) (hf : ∀ i, f i ≫ m.f i = h.f i) :
    complexHomOfMonicFactorization m h f hf ≫ m = h := by
  ext i
  exact hf i

end DGAlgebra

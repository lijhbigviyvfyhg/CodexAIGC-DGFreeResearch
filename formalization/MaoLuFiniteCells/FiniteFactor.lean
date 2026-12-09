import MaoLuFiniteCells.CompactTriangles
import Mathlib.CategoryTheory.Triangulated.Subcategory

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
noncomputable section
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An actual factorization through an object satisfying P. -/
def FactorsThrough (P : ObjectProperty C) {X Y : C} (f : X⟶Y) : Prop :=
  ∃ Z : C, P Z ∧ ∃ a : X⟶Z, ∃ b : Z⟶Y, a≫b=f

/-- Every map from every actual compact source has an actual P factorization. -/
def CompactFactor (P : ObjectProperty C) : ObjectProperty C := fun Y =>
  ∀ (X : C), MaoLuCompact.IsCompact.{u,v,w} X → ∀ f : X⟶Y, FactorsThrough P f

theorem factorsThrough_postcomp {P : ObjectProperty C} {X Y Z : C} {f : X⟶Y}
    (hf : FactorsThrough P f) (g : Y⟶Z) : FactorsThrough P (f≫g) := by
  obtain ⟨M,hM,a,b,hab⟩ := hf
  exact ⟨M,hM,a,b≫g,by rw [←Category.assoc,hab]⟩

theorem factorsThrough_precomp {P : ObjectProperty C} {X Y Z : C} (f : X⟶Y)
    {g : Y⟶Z} (hg : FactorsThrough P g) : FactorsThrough P (f≫g) := by
  obtain ⟨M,hM,a,b,hab⟩ := hg
  exact ⟨M,hM,f≫a,b,by rw [Category.assoc,hab]⟩

theorem finiteProperty_biprod (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] {X Y : C} (hX : P X) (hY : P Y) : P (X⊞Y) :=
  P.ext_of_isTriangulatedClosed₂ (binaryBiproductTriangle X Y)
    (binaryBiproductTriangle_distinguished X Y) hX hY

theorem factorsThrough_add (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] {X Y : C} {f g : X⟶Y}
    (hf : FactorsThrough P f) (hg : FactorsThrough P g) : FactorsThrough P (f+g) := by
  obtain ⟨F,hF,a,b,hab⟩ := hf
  obtain ⟨G,hG,c,d,hcd⟩ := hg
  exact ⟨F⊞G,finiteProperty_biprod P hF hG,biprod.lift a c,biprod.desc b d,
    by simp [hab,hcd]⟩

theorem compactFactor_iso {P : ObjectProperty C} {Y Z : C} (e : Y≅Z)
    (hY : CompactFactor.{u,v,w} P Y) : CompactFactor.{u,v,w} P Z := by
  intro X hX f
  have h := factorsThrough_postcomp (hY X hX (f≫e.inv)) e.hom
  simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using h

end
end MaoLuFiniteCells

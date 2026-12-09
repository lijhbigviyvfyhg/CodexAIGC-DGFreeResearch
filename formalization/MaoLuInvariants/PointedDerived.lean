import MaoLuInvariants.ExtAutomorphisms

namespace MaoLuInvariants
open MaoLuExt MaoLuDG CategoryTheory DGAlgebra
noncomputable section
universe u v w z

def fullyFaithfulEndEquiv {R : Type} [CommRing R]
    {C : Type u} {E : Type v} [Category.{w} C] [Category.{z} E]
    [Preadditive C] [Preadditive E] [Linear R C] [Linear R E]
    (F : C ⥤ E) [F.Additive] [F.Linear R] [F.Full] [F.Faithful] (X : C) :
    CategoryTheory.End X ≃ₐ[R] CategoryTheory.End (F.obj X) := by
  let φ : CategoryTheory.End X →ₐ[R] CategoryTheory.End (F.obj X) := functorEndAlgHom F X
  apply AlgEquiv.ofBijective φ
  constructor
  · change Function.Injective (F.map (X:=X) (Y:=X))
    exact F.map_injective
  · change Function.Surjective (F.map (X:=X) (Y:=X))
    exact F.map_surjective

abbrev trivialDerived {R : Type} [CommRing R] (D : DGData R) :=
  (homotopyToDerived (dgAlgebra D)).obj ((toModuleHomotopy (dgAlgebra D)).obj (trivialModule D))

/-- No base-linear fully faithful functor between the actual derived categories
can take the first trivial module to the second one. The preservation of the
trivial module is explicit; this does not assert unpointed derived non-equivalence. -/
theorem no_trivial_preserving_fullyFaithful (k : Type) [Field k]
    (F : HomotopyDerived (dgAlgebra (data1 k)) ⥤ HomotopyDerived (dgAlgebra (data2 k)))
    [F.Additive] [F.Linear k] [F.Full] [F.Faithful] :
    ¬Nonempty (F.obj (trivialDerived (data1 k)) ≅ trivialDerived (data2 k)) := by
  rintro ⟨e⟩
  exact ext_not_algEquiv k ⟨(fullyFaithfulEndEquiv F (trivialDerived (data1 k))).trans (conjugateEnd e)⟩

end
end MaoLuInvariants

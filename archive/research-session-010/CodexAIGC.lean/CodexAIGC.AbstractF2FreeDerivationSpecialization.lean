import «CodexAIGC.AbstractF2FreeDerivation»
import «CodexAIGC.GeneratorSquareZeroExtension»

/-!
Specialization bridge from the arbitrary-letter F₂ theorem to the frozen
three-letter (x,y,z) implementation used by the 53-slot certificate.

The bridge converts each old sparse term to the abstract term type, proves
that the abstract recursive word and polynomial derivatives are exactly the
converted old computations, and derives the old all-polynomial square-zero
conclusion from the abstract theorem.
-/

namespace CodexAIGC.AbstractF2FreeDerivationSpecialization

def liftTerm (term : Full53CoefficientSlots.Term) :
    AbstractF2FreeDerivation.Term Full53CoefficientSlots.Letter :=
  ⟨term.scalar, term.word⟩

def liftPoly (q : Full53CoefficientSlots.Poly) :
    AbstractF2FreeDerivation.Poly Full53CoefficientSlots.Letter :=
  q.map liftTerm

def abstractGenerator
    (p : Full53CoefficientSlots.Parameters)
    (a : Full53CoefficientSlots.Letter) :
    AbstractF2FreeDerivation.Poly Full53CoefficientSlots.Letter :=
  liftPoly (Full53CoefficientSlots.dLetter p a)

theorem liftPoly_add
    (q r : Full53CoefficientSlots.Poly) :
    liftPoly (Full53CoefficientSlots.addPoly q r) =
      AbstractF2FreeDerivation.addPoly (liftPoly q) (liftPoly r) := by
  simp [liftPoly, Full53CoefficientSlots.addPoly,
    AbstractF2FreeDerivation.addPoly, List.map_append]

theorem liftPoly_singleton
    (a : Bool) (w : Full53CoefficientSlots.Word) :
    liftPoly (Full53CoefficientSlots.singleton a w) =
      AbstractF2FreeDerivation.singleton a w := by
  rfl

theorem liftPoly_scale
    (a : Bool) (q : Full53CoefficientSlots.Poly) :
    liftPoly (Full53CoefficientSlots.scalePoly a q) =
      AbstractF2FreeDerivation.scalePoly a (liftPoly q) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      simp [liftPoly, liftTerm, Full53CoefficientSlots.scalePoly,
        AbstractF2FreeDerivation.scalePoly]

theorem liftPoly_mul
    (q r : Full53CoefficientSlots.Poly) :
    liftPoly (Full53CoefficientSlots.mulPoly q r) =
      AbstractF2FreeDerivation.mulPoly (liftPoly q) (liftPoly r) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      simp [liftPoly, liftTerm, Full53CoefficientSlots.mulPoly,
        AbstractF2FreeDerivation.mulPoly, List.map_append,
        List.map_flatMap, List.flatMap_map, List.map_map,
        Function.comp_def]

/-- Exact specialization of the abstract word derivation. -/
theorem abstract_dWord_specializes
    (p : Full53CoefficientSlots.Parameters)
    (w : Full53CoefficientSlots.Word) :
    AbstractF2FreeDerivation.dWord (abstractGenerator p) w =
      liftPoly (Full53CoefficientSlots.dWord p w) := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
      simp only [AbstractF2FreeDerivation.dWord,
        Full53CoefficientSlots.dWord]
      rw [liftPoly_add, liftPoly_mul, liftPoly_mul,
        liftPoly_singleton, liftPoly_singleton]
      rw [← ih]
      rfl

/-- Exact specialization of the F₂-linear polynomial derivative. -/
theorem abstract_dPoly_specializes
    (p : Full53CoefficientSlots.Parameters)
    (q : Full53CoefficientSlots.Poly) :
    AbstractF2FreeDerivation.dPoly
        (abstractGenerator p) (liftPoly q) =
      liftPoly (Full53CoefficientSlots.dPoly p q) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        AbstractF2FreeDerivation.dPoly
            (abstractGenerator p) (liftTerm term :: liftPoly rest) =
          liftPoly (Full53CoefficientSlots.dPoly p (term :: rest))
      rw [AbstractF2FreeDerivation.dPoly_cons]
      change
        AbstractF2FreeDerivation.addPoly
            (AbstractF2FreeDerivation.scalePoly term.scalar
              (AbstractF2FreeDerivation.dWord
                (abstractGenerator p) term.word))
            (AbstractF2FreeDerivation.dPoly
              (abstractGenerator p) (liftPoly rest)) =
          liftPoly
            (Full53CoefficientSlots.addPoly
              (Full53CoefficientSlots.scalePoly term.scalar
                (Full53CoefficientSlots.dWord p term.word))
              (Full53CoefficientSlots.dPoly p rest))
      rw [abstract_dWord_specializes, ih, liftPoly_add, liftPoly_scale]

theorem coeff_liftPoly
    (q : Full53CoefficientSlots.Poly)
    (w : Full53CoefficientSlots.Word) :
    AbstractF2FreeDerivation.coeff (liftPoly q) w =
      Full53CoefficientSlots.coeff q w := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        Bool.xor
            (term.scalar && decide (term.word = w))
            (AbstractF2FreeDerivation.coeff (liftPoly rest) w) =
          Bool.xor
            (term.scalar && decide (term.word = w))
            (Full53CoefficientSlots.coeff rest w)
      rw [ih]

/-- Concrete three-generator square-zero supplies the abstract
generatorwise hypothesis. -/
theorem abstract_squareZeroOnGenerators_of_concrete
    (p : Full53CoefficientSlots.Parameters)
    (h : Full53CoefficientSlots.SquareZeroOnGenerators p) :
    AbstractF2FreeDerivation.SquareZeroOnGenerators
      (abstractGenerator p) := by
  intro a w
  rw [abstractGenerator, abstract_dPoly_specializes, coeff_liftPoly]
  change
    Full53CoefficientSlots.coeff
      (Full53CoefficientSlots.dPoly p
        (Full53CoefficientSlots.dLetter p a)) w = false
  rcases h with ⟨hx, hy, hz⟩
  cases a with
  | x => exact hx w
  | y => exact hy w
  | z => exact hz w

/-- The old concrete all-polynomial result is an instance of the abstract
arbitrary-letter theorem, not a separate three-letter induction. -/
theorem concrete_d2Poly_zero_via_abstract
    (p : Full53CoefficientSlots.Parameters)
    (h : Full53CoefficientSlots.SquareZeroOnGenerators p)
    (q : Full53CoefficientSlots.Poly) :
    Full53CoefficientSlots.polyZero
      (Full53CoefficientSlots.dPoly p
        (Full53CoefficientSlots.dPoly p q)) := by
  have hAbstract :
      AbstractF2FreeDerivation.polyZero
        (AbstractF2FreeDerivation.dPoly (abstractGenerator p)
          (AbstractF2FreeDerivation.dPoly
            (abstractGenerator p) (liftPoly q))) :=
    AbstractF2FreeDerivation.d2Poly_zero_of_squareZeroOnGenerators
      (abstractGenerator p)
      (abstract_squareZeroOnGenerators_of_concrete p h)
      (liftPoly q)
  rw [abstract_dPoly_specializes p q] at hAbstract
  rw [abstract_dPoly_specializes p
    (Full53CoefficientSlots.dPoly p q)] at hAbstract
  intro w
  rw [← coeff_liftPoly]
  exact hAbstract w

end CodexAIGC.AbstractF2FreeDerivationSpecialization

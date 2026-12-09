import «CodexAIGC.Full53CoefficientSlots»

/-!
Characteristic-two extension theorem for the recursive free-word
differentiator from `CodexAIGC.Full53CoefficientSlots`.

The central theorem is the coefficientwise second-Leibniz identity

  d²(u ++ v) = d²(u) * v + u * d²(v).

Applying `d` twice initially produces two copies of `d(u) * d(v)`; their
Bool-XOR coefficients cancel over F₂.  Induction then proves that square-zero
on the three free generators implies square-zero on every word.  A second
induction proves the same statement for every finite sparse polynomial.

The source module is imported without modification.  Because its filename
contains literal dots, it is compiled first to the quoted atomic module
`«CodexAIGC.Full53CoefficientSlots»`; see `CodexAIGC.README.md` for the exact
two-stage command.

Coverage boundary: this file proves the unbounded word and finite sparse-
polynomial extension for the concrete F₂ free tensor algebra on `x,y,z` and
its existing parameterized generator differential.  It does not generalize
the result to odd characteristic (where Koszul signs must be tracked),
infinite formal series, quotient algebras, or an abstract universal-property
API for tensor algebras.
-/

namespace CodexAIGC.GeneratorSquareZeroExtension

open CodexAIGC.Full53CoefficientSlots

theorem mulPoly_nil_left (q : Poly) : mulPoly [] q = [] := by
  rfl

theorem mulPoly_nil_right (q : Poly) : mulPoly q [] = [] := by
  induction q with
  | nil => rfl
  | cons term rest ih => simp [mulPoly]

theorem mulPoly_one_left (q : Poly) :
    mulPoly (Full53CoefficientSlots.singleton true []) q = q := by
  simp [mulPoly, Full53CoefficientSlots.singleton]

theorem mulPoly_one_right (q : Poly) :
    mulPoly q (Full53CoefficientSlots.singleton true []) = q := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      simp [mulPoly, Full53CoefficientSlots.singleton]

theorem mulPoly_addPoly_left (q r s : Poly) :
    mulPoly (addPoly q r) s = addPoly (mulPoly q s) (mulPoly r s) := by
  simp [mulPoly, addPoly, List.flatMap_append]

theorem mulPoly_singleton_addPoly (a : Bool) (u : Word) (q r : Poly) :
    mulPoly (Full53CoefficientSlots.singleton a u) (addPoly q r) =
      addPoly
        (mulPoly (Full53CoefficientSlots.singleton a u) q)
        (mulPoly (Full53CoefficientSlots.singleton a u) r) := by
  simp [mulPoly, addPoly, Full53CoefficientSlots.singleton, List.map_append]

theorem mulPoly_singleton_assoc (a : Bool) (u : Word) (q r : Poly) :
    mulPoly
        (mulPoly (Full53CoefficientSlots.singleton a u) q) r =
      mulPoly (Full53CoefficientSlots.singleton a u) (mulPoly q r) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      simp [mulPoly, Full53CoefficientSlots.singleton,
        List.map_append, List.map_flatMap,
        List.flatMap_map, List.map_map, Function.comp_def,
        Bool.and_assoc, List.append_assoc]

theorem mulPoly_assoc (q r s : Poly) :
    mulPoly (mulPoly q r) s = mulPoly q (mulPoly r s) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        mulPoly
            (mulPoly
              (addPoly
                (Full53CoefficientSlots.singleton term.scalar term.word)
                rest) r) s =
          mulPoly
            (addPoly
              (Full53CoefficientSlots.singleton term.scalar term.word)
              rest) (mulPoly r s)
      rw [mulPoly_addPoly_left, mulPoly_addPoly_left,
        mulPoly_addPoly_left, mulPoly_singleton_assoc, ih]

theorem mulPoly_singletons (a b : Bool) (u v : Word) :
    mulPoly (Full53CoefficientSlots.singleton a u)
        (Full53CoefficientSlots.singleton b v) =
      Full53CoefficientSlots.singleton (a && b) (u ++ v) := by
  rfl

theorem dWord_append (p : Parameters) (u v : Word) :
    dWord p (u ++ v) =
      addPoly
        (mulPoly (dWord p u) (singleton true v))
        (mulPoly (singleton true u) (dWord p v)) := by
  induction u with
  | nil => simp [dWord, addPoly, mulPoly_one_left, mulPoly_nil_left]
  | cons a u ih =>
      change dWord p (a :: (u ++ v)) = _
      rw [dWord, ih, dWord]
      rw [mulPoly_addPoly_left]
      rw [mulPoly_singleton_addPoly]
      rw [mulPoly_assoc, mulPoly_assoc]
      rw [mulPoly_singletons]
      rw [← mulPoly_assoc
        (Full53CoefficientSlots.singleton true [a])
        (Full53CoefficientSlots.singleton true u)]
      rw [mulPoly_singletons]
      simp [addPoly, List.append_assoc]

theorem dPoly_addPoly (p : Parameters) (q r : Poly) :
    dPoly p (addPoly q r) = addPoly (dPoly p q) (dPoly p r) := by
  simp [dPoly, addPoly, List.flatMap_append]

theorem dPoly_singleton (p : Parameters) (a : Bool) (u : Word) :
    dPoly p (Full53CoefficientSlots.singleton a u) =
      scalePoly a (dWord p u) := by
  simp [dPoly, Full53CoefficientSlots.singleton]

theorem dPoly_cons (p : Parameters) (term : Term) (rest : Poly) :
    dPoly p (term :: rest) =
      addPoly (scalePoly term.scalar (dWord p term.word)) (dPoly p rest) := by
  rfl

theorem mulPoly_cons (term : Term) (rest q : Poly) :
    mulPoly (term :: rest) q =
      addPoly
        (mulPoly
          (Full53CoefficientSlots.singleton term.scalar term.word) q)
        (mulPoly rest q) := by
  simp [mulPoly, addPoly, Full53CoefficientSlots.singleton]

theorem scalePoly_addPoly (a : Bool) (q r : Poly) :
    scalePoly a (addPoly q r) =
      addPoly (scalePoly a q) (scalePoly a r) := by
  simp [scalePoly, addPoly, List.map_append]

theorem scalePoly_mulPoly_left (a : Bool) (q r : Poly) :
    scalePoly a (mulPoly q r) = mulPoly (scalePoly a q) r := by
  simp [mulPoly, scalePoly, List.map_flatMap, List.flatMap_map,
    List.map_map, Function.comp_def, Bool.and_assoc]

theorem scalePoly_mulPoly_right (a : Bool) (q r : Poly) :
    scalePoly a (mulPoly q r) = mulPoly q (scalePoly a r) := by
  simp [mulPoly, scalePoly, List.map_flatMap, List.map_map,
    Function.comp_def, Bool.and_left_comm]

theorem scalePoly_singleton (a b : Bool) (u : Word) :
    scalePoly a (Full53CoefficientSlots.singleton b u) =
      Full53CoefficientSlots.singleton (a && b) u := by
  rfl

theorem coeff_mulPoly_addPoly_right (q r s : Poly) (out : Word) :
    coeff (mulPoly q (addPoly r s)) out =
      Bool.xor (coeff (mulPoly q r) out) (coeff (mulPoly q s) out) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      rw [mulPoly_cons, mulPoly_singleton_addPoly, coeff_addPoly,
        coeff_addPoly, ih, mulPoly_cons, mulPoly_cons,
        coeff_addPoly, coeff_addPoly]
      simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

theorem coeff_dPoly_mulPoly_right_singleton
    (p : Parameters) (q : Poly) (v out : Word) :
    coeff
        (dPoly p
          (mulPoly q (Full53CoefficientSlots.singleton true v))) out =
      Bool.xor
        (coeff
          (mulPoly (dPoly p q)
            (Full53CoefficientSlots.singleton true v)) out)
        (coeff (mulPoly q (dWord p v)) out) := by
  induction q with
  | nil => simp [mulPoly_nil_left, dPoly, coeff]
  | cons term rest ih =>
      rw [mulPoly_cons, mulPoly_singletons]
      simp only [Bool.and_true]
      rw [dPoly_addPoly, dPoly_singleton, dWord_append,
        scalePoly_addPoly, scalePoly_mulPoly_left,
        scalePoly_mulPoly_left, scalePoly_singleton]
      simp only [Bool.and_true]
      rw [dPoly_cons, mulPoly_addPoly_left, mulPoly_cons]
      rw [coeff_addPoly, coeff_addPoly, coeff_addPoly, coeff_addPoly]
      rw [ih]
      simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

theorem coeff_dPoly_mulPoly_left_singleton
    (p : Parameters) (u : Word) (q : Poly) (out : Word) :
    coeff
        (dPoly p
          (mulPoly (Full53CoefficientSlots.singleton true u) q)) out =
      Bool.xor
        (coeff (mulPoly (dWord p u) q) out)
        (coeff
          (mulPoly (Full53CoefficientSlots.singleton true u)
            (dPoly p q)) out) := by
  induction q with
  | nil => simp [mulPoly_nil_right, dPoly, coeff]
  | cons term rest ih =>
      change
        coeff
            (dPoly p
              (mulPoly (Full53CoefficientSlots.singleton true u)
                (addPoly
                  (Full53CoefficientSlots.singleton term.scalar term.word)
                  rest))) out = _
      rw [mulPoly_singleton_addPoly, dPoly_addPoly, mulPoly_singletons]
      simp only [Bool.true_and]
      rw [dPoly_singleton, dWord_append, scalePoly_addPoly,
        scalePoly_mulPoly_right, scalePoly_mulPoly_right,
        scalePoly_singleton]
      simp only [Bool.and_true]
      rw [dPoly_cons, mulPoly_singleton_addPoly]
      have hcons :
          term :: rest =
            addPoly
              (Full53CoefficientSlots.singleton term.scalar term.word)
              rest := rfl
      rw [hcons, coeff_addPoly, coeff_addPoly, coeff_addPoly,
        coeff_mulPoly_addPoly_right]
      rw [ih]
      simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

/-! A word reindexing is used below only for the injective prefix/suffix
maps.  It lets coefficientwise zero pass through multiplication by a
single word without assuming a canonical sparse-list representation. -/

def reword (f : Word → Word) (q : Poly) : Poly :=
  q.map fun term => ⟨term.scalar, f term.word⟩

theorem coeff_reword_image (f : Word → Word)
    (hf : Function.Injective f) (q : Poly) (u : Word) :
    coeff (reword f q) (f u) = coeff q u := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        Bool.xor
            (term.scalar && decide (f term.word = f u))
            (coeff (reword f rest) (f u)) =
          Bool.xor
            (term.scalar && decide (term.word = u))
            (coeff rest u)
      rw [ih]
      simp [hf.eq_iff]

theorem coeff_reword_no_preimage (f : Word → Word) (q : Poly) (out : Word)
    (hNoPreimage : ∀ u : Word, f u ≠ out) :
    coeff (reword f q) out = false := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        Bool.xor
            (term.scalar && decide (f term.word = out))
            (coeff (reword f rest) out) = false
      rw [ih]
      simp [hNoPreimage]

theorem polyZero_reword_of_injective (f : Word → Word)
    (hf : Function.Injective f) (q : Poly) (hq : polyZero q) :
    polyZero (reword f q) := by
  intro out
  by_cases hPreimage : ∃ u : Word, f u = out
  · rcases hPreimage with ⟨u, rfl⟩
    rw [coeff_reword_image f hf q u]
    exact hq u
  · apply coeff_reword_no_preimage f q out
    intro u hu
    exact hPreimage ⟨u, hu⟩

theorem mulPoly_right_singleton_eq_reword (q : Poly) (v : Word) :
    mulPoly q (Full53CoefficientSlots.singleton true v) =
      reword (fun u => u ++ v) q := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        { scalar := term.scalar && true, word := term.word ++ v } ::
            mulPoly rest (Full53CoefficientSlots.singleton true v) =
          { scalar := term.scalar, word := term.word ++ v } ::
            reword (fun u => u ++ v) rest
      simp only [Bool.and_true]
      rw [ih]

theorem mulPoly_left_singleton_eq_reword (u : Word) (q : Poly) :
    mulPoly (Full53CoefficientSlots.singleton true u) q =
      reword (fun v => u ++ v) q := by
  simp [mulPoly, Full53CoefficientSlots.singleton, reword]

theorem polyZero_mulPoly_right_singleton (q : Poly) (v : Word)
    (hq : polyZero q) :
    polyZero (mulPoly q (Full53CoefficientSlots.singleton true v)) := by
  rw [mulPoly_right_singleton_eq_reword]
  apply polyZero_reword_of_injective (fun u => u ++ v)
  · intro left right h
    exact List.append_cancel_right h
  · exact hq

theorem polyZero_mulPoly_left_singleton (u : Word) (q : Poly)
    (hq : polyZero q) :
    polyZero (mulPoly (Full53CoefficientSlots.singleton true u) q) := by
  rw [mulPoly_left_singleton_eq_reword]
  apply polyZero_reword_of_injective (fun v => u ++ v)
  · intro left right h
    exact List.append_cancel_left h
  · exact hq

/-! ## The characteristic-two second-Leibniz identity -/

/-- Applying the recursive Leibniz extension twice to a concatenation gives
only the two endpoint squares.  The two identical middle terms cancel by
`b xor b = false`, which is the characteristic-two step. -/
theorem coeff_d2Word_append (p : Parameters) (u v out : Word) :
    coeff (dPoly p (dWord p (u ++ v))) out =
      Bool.xor
        (coeff
          (mulPoly (dPoly p (dWord p u))
            (Full53CoefficientSlots.singleton true v)) out)
        (coeff
          (mulPoly (Full53CoefficientSlots.singleton true u)
            (dPoly p (dWord p v))) out) := by
  rw [dWord_append, dPoly_addPoly, coeff_addPoly,
    coeff_dPoly_mulPoly_right_singleton,
    coeff_dPoly_mulPoly_left_singleton]
  generalize
    coeff (mulPoly (dWord p u) (dWord p v)) out = cross
  generalize
    coeff
      (mulPoly (dPoly p (dWord p u))
        (Full53CoefficientSlots.singleton true v)) out = leftEnd
  generalize
    coeff
      (mulPoly (Full53CoefficientSlots.singleton true u)
        (dPoly p (dWord p v))) out = rightEnd
  cases cross <;> cases leftEnd <;> cases rightEnd <;> rfl

/-! ## Extension from generators to all words and sparse polynomials -/

theorem dWord_singleton (p : Parameters) (a : Letter) :
    dWord p [a] = dGenerator p a := by
  cases a <;>
    simp [dWord, dLetter, dGenerator, addPoly, mulPoly_one_right,
      mulPoly_nil_right]

theorem generator_d2_zero_of_squareZeroOnGenerators
    (p : Parameters) (hGenerators : SquareZeroOnGenerators p) (a : Letter) :
    polyZero (dPoly p (dWord p [a])) := by
  rw [dWord_singleton]
  change polyZero (d2Generator p a)
  rcases hGenerators with ⟨hx, hy, hz⟩
  cases a with
  | x => exact hx
  | y => exact hy
  | z => exact hz

/-- Generatorwise square-zero propagates to every noncommutative word. -/
theorem d2Word_zero_of_squareZeroOnGenerators
    (p : Parameters) (hGenerators : SquareZeroOnGenerators p) (w : Word) :
    polyZero (dPoly p (dWord p w)) := by
  induction w with
  | nil =>
      intro out
      rfl
  | cons a rest ih =>
      intro out
      change coeff (dPoly p (dWord p ([a] ++ rest))) out = false
      rw [coeff_d2Word_append]
      have hLeft :
          polyZero
            (mulPoly (dPoly p (dWord p [a]))
              (Full53CoefficientSlots.singleton true rest)) :=
        polyZero_mulPoly_right_singleton
          (dPoly p (dWord p [a])) rest
          (generator_d2_zero_of_squareZeroOnGenerators p hGenerators a)
      have hRight :
          polyZero
            (mulPoly (Full53CoefficientSlots.singleton true [a])
              (dPoly p (dWord p rest))) :=
        polyZero_mulPoly_left_singleton [a]
          (dPoly p (dWord p rest)) ih
      rw [hLeft out, hRight out]
      rfl

theorem dPoly_scalePoly (p : Parameters) (a : Bool) (q : Poly) :
    dPoly p (scalePoly a q) = scalePoly a (dPoly p q) := by
  simp [dPoly, scalePoly, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, Bool.and_assoc]

theorem polyZero_scalePoly (a : Bool) (q : Poly) (hq : polyZero q) :
    polyZero (scalePoly a q) := by
  intro out
  rw [coeff_scalePoly, hq out]
  simp

/-- The same generator hypothesis propagates to every sparse F₂-polynomial.
This is the full linear extension of the preceding word theorem. -/
theorem d2Poly_zero_of_squareZeroOnGenerators
    (p : Parameters) (hGenerators : SquareZeroOnGenerators p) (q : Poly) :
    polyZero (dPoly p (dPoly p q)) := by
  induction q with
  | nil =>
      intro out
      rfl
  | cons term rest ih =>
      rw [dPoly_cons, dPoly_addPoly, dPoly_scalePoly]
      intro out
      rw [coeff_addPoly]
      have hTerm :
          polyZero
            (scalePoly term.scalar
              (dPoly p (dWord p term.word))) :=
        polyZero_scalePoly term.scalar
          (dPoly p (dWord p term.word))
          (d2Word_zero_of_squareZeroOnGenerators
            p hGenerators term.word)
      rw [hTerm out, ih out]
      rfl

/-- The finite 53-slot certificate therefore controls `d²` on the entire
free algebra, not only on its generators. -/
theorem d2Poly_zero_of_all53SlotsZero
    (p : Parameters) (hSlots : All53SlotsZero p) (q : Poly) :
    polyZero (dPoly p (dPoly p q)) :=
  d2Poly_zero_of_squareZeroOnGenerators p
    ((squareZeroOnGenerators_iff_all_53_slots_zero p).mpr hSlots) q

/-- Formula-table version of `d2Poly_zero_of_all53SlotsZero`. -/
theorem d2Poly_zero_of_all53FormulasZero
    (p : Parameters)
    (hFormulas :
      ∀ slot : Slot, slot ∈ allSlots → formulaSlot p slot = false)
    (q : Poly) :
    polyZero (dPoly p (dPoly p q)) :=
  d2Poly_zero_of_squareZeroOnGenerators p
    ((squareZeroOnGenerators_iff_all_53_formulas_zero p).mpr hFormulas) q

end CodexAIGC.GeneratorSquareZeroExtension

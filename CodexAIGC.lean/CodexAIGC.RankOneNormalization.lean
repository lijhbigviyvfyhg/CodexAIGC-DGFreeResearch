/-!
Finite Lean 4 certificate for the missing linear-normalization step in the
rank-one branch of the `(1,1,2)` DG-free-algebra classification over F₂.

Write the degree-one space as `U = F₂{x,y}` and the linear part of the
differential as a nonzero functional `ell : U -> F₂ z`.  The first theorem
constructs an adapted ordered basis `(v,w)` with

  ell(v)=1,  ell(w)=0.

For an arbitrary quadratic part `q : U -> U tensor U`, the old coordinates
of `d(v)` are `q(v)+z`.  Replacing the degree-two generator by

  z' := d(v) = z+q(v)

changes coordinates by an involution.  The final theorem verifies that in
the new coordinates `d(v)=z'` and `d(w)=q(w)` has no `z'` component.

Together with `CodexAIGC.RankOneNormalForms.lean`, this certifies the formerly
missing adapted-basis and `z`-translation portion of the route from a general
nonzero rank-one linear part to the two normalized coefficient forms.  The
induced change from the old quadratic word basis to `(vv,vw,wv,ww)` is still
used as ordinary finite-dimensional linear algebra rather than formalized
here.  This file also does not formalize the tensor algebra, derivation
extension, or arbitrary-field linear algebra.
-/

namespace CodexAIGC.RankOneNormalization

/-- A vector of the two-dimensional F₂-space. -/
structure Vec2 where
  x : Bool
  y : Bool
deriving DecidableEq, Repr

def zeroVec : Vec2 := ⟨false, false⟩
def ex : Vec2 := ⟨true, false⟩
def ey : Vec2 := ⟨false, true⟩

def addVec (u v : Vec2) : Vec2 :=
  ⟨Bool.xor u.x v.x, Bool.xor u.y v.y⟩

def scaleVec (a : Bool) (u : Vec2) : Vec2 :=
  ⟨a && u.x, a && u.y⟩

def linComb (v w : Vec2) (a b : Bool) : Vec2 :=
  addVec (scaleVec a v) (scaleVec b w)

/-- A finite definition of an ordered basis: unique coordinates and
existence of coordinates for every vector. -/
def IsBasis (v w : Vec2) : Prop :=
  (∀ a b a' b' : Bool,
      linComb v w a b = linComb v w a' b' -> a = a' ∧ b = b') ∧
  (∀ u : Vec2, ∃ a b : Bool, linComb v w a b = u)

def exPlusEy : Vec2 := addVec ex ey

theorem ex_ey_isBasis : IsBasis ex ey := by
  constructor
  · intro a b a' b' h
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp_all [linComb, addVec, scaleVec, ex, ey]
  · intro u
    rcases u with ⟨ux, uy⟩
    exact ⟨ux, uy, by cases ux <;> cases uy <;> rfl⟩

theorem ey_ex_isBasis : IsBasis ey ex := by
  constructor
  · intro a b a' b' h
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp_all [linComb, addVec, scaleVec, ex, ey]
  · intro u
    rcases u with ⟨ux, uy⟩
    exact ⟨uy, ux, by cases ux <;> cases uy <;> rfl⟩

theorem ex_exPlusEy_isBasis : IsBasis ex exPlusEy := by
  constructor
  · intro a b a' b' h
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp_all [linComb, addVec, scaleVec, ex, ey, exPlusEy]
  · intro u
    rcases u with ⟨ux, uy⟩
    exact ⟨Bool.xor ux uy, uy, by cases ux <;> cases uy <;> rfl⟩

/-- Coordinates of a linear functional on the basis `(x,y)`. -/
structure LinForm where
  atX : Bool
  atY : Bool
deriving DecidableEq, Repr

def zeroForm : LinForm := ⟨false, false⟩

def eval (ell : LinForm) (u : Vec2) : Bool :=
  Bool.xor (ell.atX && u.x) (ell.atY && u.y)

/-- Every nonzero functional on F₂² admits an adapted ordered basis.  The
three nonzero functionals are handled explicitly. -/
theorem nonzero_form_has_adapted_basis (ell : LinForm)
    (hNonzero : ell ≠ zeroForm) :
    ∃ v w : Vec2,
      IsBasis v w ∧ eval ell v = true ∧ eval ell w = false := by
  rcases ell with ⟨a, b⟩
  cases a <;> cases b
  · exact False.elim (hNonzero rfl)
  · exact ⟨ey, ex, ey_ex_isBasis, rfl, rfl⟩
  · exact ⟨ex, ey, ex_ey_isBasis, rfl, rfl⟩
  · exact ⟨ex, exPlusEy, ex_exPlusEy_isBasis, rfl, rfl⟩

/-- Coefficients of a quadratic expression in the ordered old basis
`(xx,xy,yx,yy)`. -/
structure Quad where
  xx : Bool
  xy : Bool
  yx : Bool
  yy : Bool
deriving DecidableEq, Repr

def zeroQuad : Quad := ⟨false, false, false, false⟩

def addQuad (p q : Quad) : Quad :=
  ⟨Bool.xor p.xx q.xx, Bool.xor p.xy q.xy,
   Bool.xor p.yx q.yx, Bool.xor p.yy q.yy⟩

def scaleQuad (a : Bool) (q : Quad) : Quad :=
  ⟨a && q.xx, a && q.xy, a && q.yx, a && q.yy⟩

theorem addQuad_self (q : Quad) : addQuad q q = zeroQuad := by
  rcases q with ⟨qxx, qxy, qyx, qyy⟩
  cases qxx <;> cases qxy <;> cases qyx <;> cases qyy <;> rfl

theorem scaleQuad_true (q : Quad) : scaleQuad true q = q := by
  rcases q with ⟨qxx, qxy, qyx, qyy⟩
  cases qxx <;> cases qxy <;> cases qyx <;> cases qyy <;> rfl

theorem scaleQuad_false (q : Quad) : scaleQuad false q = zeroQuad := by
  rcases q with ⟨qxx, qxy, qyx, qyy⟩
  rfl

theorem addQuad_zero (q : Quad) : addQuad q zeroQuad = q := by
  rcases q with ⟨qxx, qxy, qyx, qyy⟩
  cases qxx <;> cases qxy <;> cases qyx <;> cases qyy <;> rfl

/-- A linear quadratic map `q : U -> U tensor U`, specified on `x,y`. -/
structure QuadMap where
  onX : Quad
  onY : Quad
deriving DecidableEq, Repr

def qEval (q : QuadMap) (u : Vec2) : Quad :=
  addQuad (scaleQuad u.x q.onX) (scaleQuad u.y q.onY)

/-- Coordinates in degree two: a quadratic part plus the old `z`-coefficient. -/
structure DegTwo where
  quad : Quad
  z : Bool
deriving DecidableEq, Repr

def pureZ : DegTwo := ⟨zeroQuad, true⟩
def pureQuad (q : Quad) : DegTwo := ⟨q, false⟩

/-- Degree-one differential with linear part `ell` and quadratic part `q`. -/
def dOne (ell : LinForm) (q : QuadMap) (u : Vec2) : DegTwo :=
  ⟨qEval q u, eval ell u⟩

/-- Coordinate change induced by `z' = z+h`.  Since the characteristic is
two, old and new coordinates are related by the same map. -/
def shiftZ (h : Quad) (r : DegTwo) : DegTwo :=
  ⟨addQuad r.quad (scaleQuad r.z h), r.z⟩

/-- The quadratic translation is an involution, hence a valid invertible
graded change of degree-two coordinates. -/
theorem shiftZ_involutive (h : Quad) (r : DegTwo) :
    shiftZ h (shiftZ h r) = r := by
  rcases h with ⟨hxx, hxy, hyx, hyy⟩
  rcases r with ⟨⟨rxx, rxy, ryx, ryy⟩, rz⟩
  cases hxx <;> cases hxy <;> cases hyx <;> cases hyy <;>
    cases rxx <;> cases rxy <;> cases ryx <;> cases ryy <;>
    cases rz <;> rfl

theorem shiftZ_injective (h : Quad) :
    ∀ r s : DegTwo, shiftZ h r = shiftZ h s -> r = s := by
  intro r s hrs
  have h' : shiftZ h (shiftZ h r) = shiftZ h (shiftZ h s) :=
    congrArg (shiftZ h) hrs
  rw [shiftZ_involutive, shiftZ_involutive] at h'
  exact h'

theorem shift_dOne_of_eval_true (ell : LinForm) (q : QuadMap) (v : Vec2)
    (hv : eval ell v = true) :
    shiftZ (qEval q v) (dOne ell q v) = pureZ := by
  rw [show dOne ell q v = ⟨qEval q v, true⟩ by simp [dOne, hv]]
  simp [shiftZ, pureZ, scaleQuad_true, addQuad_self]

theorem shift_dOne_of_eval_false (ell : LinForm) (q : QuadMap) (w : Vec2)
    (hw : eval ell w = false) :
    shiftZ (qEval q w) (dOne ell q w) = pureQuad (qEval q w) := by
  rw [show dOne ell q w = ⟨qEval q w, false⟩ by simp [dOne, hw]]
  simp [shiftZ, pureQuad, scaleQuad_false, addQuad_zero]

/-- Complete finite normalization statement.  For every nonzero linear
part and every quadratic part there is an adapted basis `(v,w)` and an
invertible quadratic translation `z' = z+q(v)` for which

  d(v)=z',  d(w)=q(w).

The explicit involution clause is included so the conclusion records that
this is a coordinate change, not merely an equality of displayed vectors. -/
theorem rankOne_linear_normalization (ell : LinForm)
    (hNonzero : ell ≠ zeroForm) (q : QuadMap) :
    ∃ v w : Vec2,
      IsBasis v w ∧
      shiftZ (qEval q v) (dOne ell q v) = pureZ ∧
      shiftZ (qEval q v) (dOne ell q w) = pureQuad (qEval q w) ∧
      (∀ r : DegTwo, shiftZ (qEval q v) (shiftZ (qEval q v) r) = r) := by
  obtain ⟨v, w, hBasis, hv, hw⟩ :=
    nonzero_form_has_adapted_basis ell hNonzero
  refine ⟨v, w, hBasis, ?_, ?_, ?_⟩
  · exact shift_dOne_of_eval_true ell q v hv
  · rw [show dOne ell q w = ⟨qEval q w, false⟩ by simp [dOne, hw]]
    simp [shiftZ, pureQuad, scaleQuad_false, addQuad_zero]
  · intro r
    exact shiftZ_involutive (qEval q v) r

/-- There is only one nonzero vector in the kernel of a nonzero functional
on F₂².  This small fact is what prevents a residual stabilizer from
rescaling the kernel generator over F₂. -/
theorem unique_nonzero_kernel_vector (ell : LinForm) (u w : Vec2)
    (hEll : ell ≠ zeroForm) (hu : u ≠ zeroVec) (hw : w ≠ zeroVec)
    (huKernel : eval ell u = false) (hwKernel : eval ell w = false) :
    u = w := by
  rcases ell with ⟨lx, ly⟩
  rcases u with ⟨ux, uy⟩
  rcases w with ⟨wx, wy⟩
  cases lx <;> cases ly <;> cases ux <;> cases uy <;>
    cases wx <;> cases wy <;>
    simp_all [zeroForm, zeroVec, eval]

/-- A two-by-two F₂-linear endomorphism, stored by rows. -/
structure LinEnd where
  xx : Bool
  xy : Bool
  yx : Bool
  yy : Bool
deriving DecidableEq, Repr

def applyEnd (P : LinEnd) (u : Vec2) : Vec2 :=
  ⟨Bool.xor (P.xx && u.x) (P.xy && u.y),
   Bool.xor (P.yx && u.x) (P.yy && u.y)⟩

def InjectiveEnd (P : LinEnd) : Prop :=
  ∀ u v : Vec2, applyEnd P u = applyEnd P v -> u = v

def PreservesForm (ell : LinForm) (P : LinEnd) : Prop :=
  ∀ u : Vec2, eval ell (applyEnd P u) = eval ell u

theorem applyEnd_zero (P : LinEnd) : applyEnd P zeroVec = zeroVec := by
  rcases P with ⟨pxx, pxy, pyx, pyy⟩
  cases pxx <;> cases pxy <;> cases pyx <;> cases pyy <;> rfl

/-- An invertible linear change preserving the rank-one functional fixes
the nonzero kernel vector.  Thus the surviving coefficient of `w²` cannot
be altered by the residual GL₂(F₂)-stabilizer. -/
theorem stabilizer_fixes_kernel_generator (ell : LinForm) (w : Vec2)
    (hEll : ell ≠ zeroForm) (hw : w ≠ zeroVec)
    (hwKernel : eval ell w = false) (P : LinEnd)
    (hInjective : InjectiveEnd P) (hPreserves : PreservesForm ell P) :
    applyEnd P w = w := by
  have hPwNonzero : applyEnd P w ≠ zeroVec := by
    intro hPwZero
    have hImages : applyEnd P w = applyEnd P zeroVec := by
      rw [applyEnd_zero]
      exact hPwZero
    exact hw (hInjective w zeroVec hImages)
  have hPwKernel : eval ell (applyEnd P w) = false := by
    calc
      eval ell (applyEnd P w) = eval ell w := hPreserves w
      _ = false := hwKernel
  exact unique_nonzero_kernel_vector ell (applyEnd P w) w
    hEll hPwNonzero hw hPwKernel hwKernel

/-- Abstract coefficient-level formulation of `d²=0` on degree one. -/
def SquareZeroOnDegreeOne {Target : Type} (zeroTarget : Target)
    (dHigher : DegTwo -> Target) (ell : LinForm) (q : QuadMap) : Prop :=
  ∀ u : Vec2, dHigher (dOne ell q u) = zeroTarget

/-- If `z'` is defined to be `d(v)`, the square-zero identity immediately
gives `d(z')=0`.  Keeping this statement abstract avoids pretending that
the whole tensor-algebra derivation has been formalized here. -/
theorem new_generator_is_closed {Target : Type} (zeroTarget : Target)
    (dHigher : DegTwo -> Target) (ell : LinForm) (q : QuadMap)
    (hSquareZero : SquareZeroOnDegreeOne zeroTarget dHigher ell q)
    (v : Vec2) :
    dHigher (dOne ell q v) = zeroTarget :=
  hSquareZero v

end CodexAIGC.RankOneNormalization

import MaoLuDG.NormalForms
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace MaoLuDG
noncomputable section
variable {R : Type} [CommRing R]

def signMap (R : Type) [CommRing R] : PaperAlgebra R →ₐ[R] PaperAlgebra R :=
  FreeAlgebra.lift R (fun i => -gen R i)

@[simp] theorem signMap_gen (i : Fin 3) : signMap R (gen R i) = -gen R i := by
  simp [signMap,gen]

theorem signMap_word (w : List (Fin 3)) : signMap R (word R w)=(-1:R)^w.length • word R w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    change signMap R (gen R a*word R w)=(-1:R)^(w.length+1) • (gen R a*word R w)
    rw [map_mul,signMap_gen,ih,pow_succ,mul_smul,neg_one_smul]
    simp [neg_mul,mul_smul_comm]

theorem signMap_inDegree {n : ℕ} {x : PaperAlgebra R} (hx : InDegree n x) :
    signMap R x=(-1:R)^n • x := by
  refine inDegree_induction (P:=fun x => signMap R x=(-1:R)^n • x) (by simp) ?_ ?_ ?_ hx
  · intro w hw; simpa only [hw] using signMap_word (R:=R) w
  · intro x y hx hy; simp [hx,hy,smul_add]
  · intro r x hx
    rw [map_smul,hx,smul_comm r ((-1:R)^n) x]

@[simp] theorem signMap_signMap (x : PaperAlgebra R) : signMap R (signMap R x)=x := by
  have h : (signMap R).comp (signMap R)=AlgHom.id R (PaperAlgebra R) := by
    apply FreeAlgebra.hom_ext
    funext i
    change signMap R (signMap R (gen R i))=gen R i
    simp
  exact DFunLike.congr_fun h x

theorem freeD_sign_leibniz (delta : Fin 3 → CodexAIGC.KoszulSparseDerivation.Poly R (Fin 3))
    (x y : PaperAlgebra R) :
    freeD allOdd delta (x*y)=freeD allOdd delta x*y+signMap R x*freeD allOdd delta y := by
  refine word_induction (P:=fun x => freeD allOdd delta (x*y)=
    freeD allOdd delta x*y+signMap R x*freeD allOdd delta y) (by simp) ?_ ?_ ?_ x
  · intro w
    rw [signMap_inDegree (inDegree_word w),smul_mul_assoc]
    exact freeD_graded_leibniz delta (inDegree_word w) y
  · intro x z hx hz
    simp only [add_mul,map_add,hx,hz]
    abel
  · intro r x hx
    simp only [smul_mul_assoc,map_smul,hx,smul_add]

/-- All structure laws are proved for the actual free-algebra differential before packaging. -/
structure DGData (R : Type) [CommRing R] where
  d : PaperAlgebra R →ₗ[R] PaperAlgebra R
  square_zero : ∀ x, d (d x)=0
  scalar_zero : ∀ r, d (algebraMap R (PaperAlgebra R) r)=0
  degree : ∀ {n} {x}, InDegree n x → InDegree (n+1) (d x)
  leibniz : ∀ x y, d (x*y)=d x*y+signMap R x*d y

def data1 (R : Type) [CommRing R] : DGData R where
  d := d1 R
  square_zero := d1_square_zero
  scalar_zero := d1_scalar
  degree := d1_degree
  leibniz := freeD_sign_leibniz (delta1 R)

def data2 (R : Type) [CommRing R] : DGData R where
  d := d2 R
  square_zero := d2_square_zero
  scalar_zero := d2_scalar
  degree := d2_degree
  leibniz := freeD_sign_leibniz (delta2 R)

variable (D : DGData R)

theorem DGData.sign_anticommutes (x : PaperAlgebra R) : D.d (signMap R x) = -signMap R (D.d x) := by
  have h : D.d.comp (signMap R).toLinearMap = -((signMap R).toLinearMap.comp D.d) := by
    apply linear_word_ext
    intro w
    change D.d (signMap R (word R w)) = -signMap R (D.d (word R w))
    rw [signMap_inDegree (inDegree_word w),map_smul,signMap_inDegree (D.degree (inDegree_word w))]
    simp [pow_succ,mul_smul]
  exact DFunLike.congr_fun h x

def cyclesAlgebra : Subalgebra R (PaperAlgebra R) where
  carrier := {x | D.d x=0}
  zero_mem' := map_zero _
  one_mem' := by simpa using D.scalar_zero 1
  add_mem' := by
    intro x y hx hy
    change D.d x=0 at hx
    change D.d y=0 at hy
    change D.d (x+y)=0
    rw [map_add,hx,hy,add_zero]
  mul_mem' := by
    intro x y hx hy
    change D.d x=0 at hx
    change D.d y=0 at hy
    change D.d (x*y)=0
    rw [D.leibniz,hx,hy,zero_mul,mul_zero,add_zero]
  algebraMap_mem' := D.scalar_zero

def boundaryIdeal : Ideal (cyclesAlgebra D) where
  carrier := {x | (x : PaperAlgebra R) ∈ LinearMap.range D.d}
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u+v,?_⟩
    change D.d (u+v)=x.val+y.val
    rw [map_add,hu,hv]
  smul_mem' := by
    rintro x y ⟨v,hv⟩
    refine ⟨signMap R x.val*v,?_⟩
    have hx : D.d (signMap R x.val)=0 := by rw [D.sign_anticommutes,x.property,map_zero,neg_zero]
    change D.d (signMap R x.val*v)=x.val*y.val
    rw [D.leibniz,hx,zero_mul,zero_add,signMap_signMap,hv]

instance boundaryIdeal_twoSided : (boundaryIdeal D).IsTwoSided where
  mul_mem_of_left := by
    rintro x y ⟨v,hv⟩
    refine ⟨v*y.val,?_⟩
    change D.d (v*y.val)=x.val*y.val
    have hy : D.d y.val=0 := y.property
    rw [D.leibniz,hy,mul_zero,add_zero,hv]

abbrev CohomologyRing := cyclesAlgebra D ⧸ boundaryIdeal D

def cohomologyMk : cyclesAlgebra D →ₐ[R] CohomologyRing D :=
  Ideal.Quotient.mkₐ R (boundaryIdeal D)

def closedClass (x : PaperAlgebra R) (hx : D.d x=0) : CohomologyRing D := cohomologyMk D ⟨x,hx⟩

theorem closedClass_eq_zero_iff (x : PaperAlgebra R) (hx : D.d x=0) :
    closedClass D x hx=0 ↔ x ∈ LinearMap.range D.d := Ideal.Quotient.eq_zero_iff_mem

theorem closedClass_boundary (v : PaperAlgebra R) :
    closedClass D (D.d v) (D.square_zero v)=0 := (closedClass_eq_zero_iff D _ _).mpr ⟨v,rfl⟩

end
end MaoLuDG

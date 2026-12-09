import MaoLuKernelRecovery

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory
noncomputable section
variable {R : Type} [CommRing R]

theorem homogeneousHom_word (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i))) (w : List (Fin 3)) :
    InDegree w.length (f (word R w)) := by
  induction w with
  | nil => simpa using (inDegree_scalar (R := R) (L := Fin 3) 1)
  | cons i w ih =>
    simpa only [word_cons, show FreeAlgebra.ι R i = gen R i from rfl, map_mul,
      List.length_cons, Nat.add_comm] using inDegree_mul (hf i) ih

theorem homogeneousHom_degree (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i))) {n : ℕ} {x : PaperAlgebra R} (hx : InDegree n x) :
    InDegree n (f x) := by
  refine inDegree_induction (P := fun x => InDegree n (f x)) (by simpa using inDegree_zero (R := R) (L := Fin 3) n) ?_ ?_ ?_ hx
  · intro w hw; exact hw ▸ homogeneousHom_word f hf w
  · intro x y hx hy; simpa only [map_add] using inDegree_add hx hy
  · intro r x hx; simpa only [map_smul] using inDegree_smul r hx

theorem homogeneousHom_sign (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i))) (x : PaperAlgebra R) :
    f (signMap R x) = signMap R (f x) := by
  have h : f.comp (signMap R) = (signMap R).comp f := by
    apply FreeAlgebra.hom_ext
    funext i
    change f (signMap R (gen R i)) = signMap R (f (gen R i))
    rw [signMap_gen, map_neg, signMap_inDegree (hf i)]
    simp
  exact DFunLike.congr_fun h x

theorem homogeneousHom_d (D E : DGData R) (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i)))
    (hd : ∀ i, E.d (f (gen R i)) = f (D.d (gen R i))) (x : PaperAlgebra R) :
    E.d (f x) = f (D.d x) := by
  have h : E.d.comp f.toLinearMap = f.toLinearMap.comp D.d := by
    apply linear_word_ext
    intro w
    change E.d (f (word R w)) = f (D.d (word R w))
    induction w with
    | nil =>
      rw [word_nil, map_one]
      change E.d 1 = f (D.d 1)
      rw [show E.d 1 = 0 from by simpa using E.scalar_zero 1,
        show D.d 1 = 0 from by simpa using D.scalar_zero 1, map_zero]
    | cons i w ih =>
      change E.d (f (gen R i * word R w)) = f (D.d (gen R i * word R w))
      rw [map_mul, E.leibniz, D.leibniz, map_add, map_mul, map_mul, hd i, ih,
        homogeneousHom_sign f hf]
  exact DFunLike.congr_fun h x


end
end MaoLuExplicitLifts

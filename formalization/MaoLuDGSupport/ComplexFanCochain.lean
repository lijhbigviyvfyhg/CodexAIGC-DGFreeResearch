import DGAlgebra.HomComplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

universe u
open CategoryTheory Limits HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {S : Type u}
  (K : S → Complex.{u,u} R) {P : Complex.{u,u} R}
  (π : ∀ s, P ⟶ K s) (hπ : IsLimit (Fan.mk P π))

def complexFanComponentIsLimit (q : ℤ) :
    IsLimit (Fan.mk (P.X q) (fun s => (π s).f q)) :=
  isLimitFanMkObjOfIsLimit (eval (ModuleCat R) (ComplexShape.up ℤ) q) K π hπ

def complexFanCochainLift {N : Complex.{u,u} R} {n : ℤ}
    (f : ∀ s, Cochain N (K s) n) : Cochain N P n :=
  Cochain.mk fun p q hpq =>
    (complexFanComponentIsLimit K π hπ q).lift (Fan.mk (N.X p) (fun s => (f s).v p q hpq))

@[reassoc]
theorem complexFanCochainLift_π_v {N : Complex.{u,u} R} {n : ℤ}
    (f : ∀ s, Cochain N (K s) n) (p q : ℤ) (hpq : p + n = q) (s : S) :
    (complexFanCochainLift K π hπ f).v p q hpq ≫ (π s).f q = (f s).v p q hpq :=
  Fan.IsLimit.lift_proj _ (complexFanComponentIsLimit K π hπ q) s

theorem complexFanCochainLift_π {N : Complex.{u,u} R} {n : ℤ}
    (f : ∀ s, Cochain N (K s) n) (s : S) :
    (complexFanCochainLift K π hπ f).comp (Cochain.ofHom (π s)) (add_zero n) = f s := by
  apply Cochain.ext
  intro p q hpq
  simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, complexFanCochainLift_π_v]

include hπ in
theorem complexFanCochain_hom_ext {N : Complex.{u,u} R} {n : ℤ}
    {f g : Cochain N P n}
    (h : ∀ s, f.comp (Cochain.ofHom (π s)) (add_zero n) =
      g.comp (Cochain.ofHom (π s)) (add_zero n)) : f = g := by
  apply Cochain.ext
  intro p q hpq
  apply Fan.IsLimit.hom_ext (complexFanComponentIsLimit K π hπ q)
  intro s
  simpa only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v] using
    Cochain.congr_v (h s) p q hpq

theorem complexFanCochainLift_δ {N : Complex.{u,u} R} {n m : ℤ}
    (f : ∀ s, Cochain N (K s) n) :
    δ n m (complexFanCochainLift K π hπ f) =
      complexFanCochainLift K π hπ (fun s => δ n m (f s)) := by
  apply complexFanCochain_hom_ext K π hπ
  intro s
  rw [← δ_comp_ofHom, complexFanCochainLift_π, complexFanCochainLift_π]

end DGAlgebra

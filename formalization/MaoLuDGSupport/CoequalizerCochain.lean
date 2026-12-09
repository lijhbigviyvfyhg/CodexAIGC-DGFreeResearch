import DGAlgebra.HomComplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

universe u
open CategoryTheory Limits HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {X Y K : Complex.{u, u} R}

def coequalizerComponentIsColimit (f g : X ⟶ Y) (p : ℤ) :=
  isColimitOfHasCoequalizerOfPreservesColimit
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) p) f g

def coequalizerCochainDesc (f g : X ⟶ Y) {n : ℤ} (t : Cochain Y K n)
    (ht : (Cochain.ofHom f).comp t (zero_add n) =
      (Cochain.ofHom g).comp t (zero_add n)) : Cochain (coequalizer f g) K n :=
  Cochain.mk fun p q hpq =>
    Cofork.IsColimit.desc (coequalizerComponentIsColimit f g p) (t.v p q hpq) (by
      have h := Cochain.congr_v ht p q hpq
      simpa only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] using h)

@[reassoc (attr := simp)]
theorem coequalizerπ_cochainDesc_v (f g : X ⟶ Y) {n : ℤ} (t : Cochain Y K n)
    (ht : (Cochain.ofHom f).comp t (zero_add n) =
      (Cochain.ofHom g).comp t (zero_add n)) (p q : ℤ) (hpq : p + n = q) :
    (coequalizer.π f g).f p ≫ (coequalizerCochainDesc f g t ht).v p q hpq = t.v p q hpq := by
  exact Cofork.IsColimit.π_desc' (coequalizerComponentIsColimit f g p) _ _

theorem coequalizerπ_cochainDesc (f g : X ⟶ Y) {n : ℤ} (t : Cochain Y K n)
    (ht : (Cochain.ofHom f).comp t (zero_add n) =
      (Cochain.ofHom g).comp t (zero_add n)) :
    (Cochain.ofHom (coequalizer.π f g)).comp (coequalizerCochainDesc f g t ht)
      (zero_add n) = t := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, coequalizerπ_cochainDesc_v]

theorem coequalizerCochain_hom_ext (f g : X ⟶ Y) {n : ℤ}
    {s t : Cochain (coequalizer f g) K n}
    (h : (Cochain.ofHom (coequalizer.π f g)).comp s (zero_add n) =
      (Cochain.ofHom (coequalizer.π f g)).comp t (zero_add n)) : s = t := by
  apply Cochain.ext
  intro p q hpq
  apply (cancel_epi ((coequalizer.π f g).f p)).1
  have hc := Cochain.congr_v h p q hpq
  simpa only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] using hc

theorem coequalizerCochainDesc_δ (f g : X ⟶ Y) {n : ℤ} (t : Cochain Y K n)
    (ht : (Cochain.ofHom f).comp t (zero_add n) =
      (Cochain.ofHom g).comp t (zero_add n))
    (hδ : (Cochain.ofHom f).comp (δ n (n + 1) t) (zero_add (n + 1)) =
      (Cochain.ofHom g).comp (δ n (n + 1) t) (zero_add (n + 1))) :
    δ n (n + 1) (coequalizerCochainDesc f g t ht) =
      coequalizerCochainDesc f g (δ n (n + 1) t) hδ := by
  apply coequalizerCochain_hom_ext f g
  rw [← δ_ofHom_comp, coequalizerπ_cochainDesc, coequalizerπ_cochainDesc]

end DGAlgebra

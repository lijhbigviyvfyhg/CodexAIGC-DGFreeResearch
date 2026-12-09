import MaoLuDGSupport.CoequalizerCochain
import DGAlgebra.ModuleRelativeTensorFunctor

universe u
open CategoryTheory MonoidalCategory Limits HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def IsRelativeTensorBalanced (M : RightModule A) (N : LeftModule A)
    {K : Complex.{u, u} R} {n : ℤ} (t : Cochain (M.X ⊗ N.X) K n) : Prop :=
  (Cochain.ofHom (relativeTensorActionRight M N)).comp t (zero_add n) =
    (Cochain.ofHom (relativeTensorActionLeft M N)).comp t (zero_add n)

def relativeTensorCochainDesc (M : RightModule A) (N : LeftModule A)
    {K : Complex.{u, u} R} {n : ℤ} (t : Cochain (M.X ⊗ N.X) K n)
    (ht : IsRelativeTensorBalanced M N t) : Cochain (relativeTensor M N) K n :=
  coequalizerCochainDesc (relativeTensorActionRight M N) (relativeTensorActionLeft M N) t ht

theorem relativeTensorπ_cochainDesc (M : RightModule A) (N : LeftModule A)
    {K : Complex.{u, u} R} {n : ℤ} (t : Cochain (M.X ⊗ N.X) K n)
    (ht : IsRelativeTensorBalanced M N t) :
    (Cochain.ofHom (relativeTensorπ M N)).comp (relativeTensorCochainDesc M N t ht)
      (zero_add n) = t := coequalizerπ_cochainDesc _ _ _ _

theorem relativeTensorCochain_hom_ext (M : RightModule A) (N : LeftModule A)
    {K : Complex.{u, u} R} {n : ℤ} {s t : Cochain (relativeTensor M N) K n}
    (h : (Cochain.ofHom (relativeTensorπ M N)).comp s (zero_add n) =
      (Cochain.ofHom (relativeTensorπ M N)).comp t (zero_add n)) : s = t :=
  coequalizerCochain_hom_ext _ _ h

theorem IsRelativeTensorBalanced.differential (M : RightModule A) (N : LeftModule A)
    {K : Complex.{u, u} R} {n : ℤ} {t : Cochain (M.X ⊗ N.X) K n}
    (ht : IsRelativeTensorBalanced M N t) : IsRelativeTensorBalanced M N (δ n (n + 1) t) := by
  have h := congrArg (δ n (n + 1)) ht
  simpa only [δ_ofHom_comp] using h

theorem relativeTensorCochainDesc_differential (M : RightModule A) (N : LeftModule A)
    {K : Complex.{u, u} R} {n : ℤ} (t : Cochain (M.X ⊗ N.X) K n)
    (ht : IsRelativeTensorBalanced M N t) :
    δ n (n + 1) (relativeTensorCochainDesc M N t ht) =
      relativeTensorCochainDesc M N (δ n (n + 1) t) (ht.differential M N) :=
  coequalizerCochainDesc_δ _ _ t ht _

end DGAlgebra

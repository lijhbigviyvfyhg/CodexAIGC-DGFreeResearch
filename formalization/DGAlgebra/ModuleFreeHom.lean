import DGAlgebra.ModuleFree
import DGAlgebra.ModuleTensorHom
import DGAlgebra.TensorCochainInterchange

/-! The free DG module functor on homogeneous maps and actual A-linear homotopies. -/

universe u

open CategoryTheory HomologicalComplex MonoidalCategory
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

theorem isALinear_freeModuleCochain {K L : Complex.{u, u} R} {n : ℤ} (f : Cochain K L n) :
    IsALinear (M := freeModule A K) (N := freeModule A L) (tensorLeftCochain A.X f) := by
  intro i t hit a
  have hK : actionCochain (freeModule A K) i a =
      tensorRightCochain (actionCochain (regularModule A) i a) K :=
    rightTensor_actionCochain (regularModule A) K i a
  have hL : actionCochain (freeModule A L) i a =
      tensorRightCochain (actionCochain (regularModule A) i a) L :=
    rightTensor_actionCochain (regularModule A) L i a
  rw [hK, hL]
  exact tensorCochain_interchange (actionCochain (regularModule A) i a) f hit

def freeModuleCochain {K L : Complex.{u, u} R} {n : ℤ} (f : Cochain K L n) :
    aLinearCochains (freeModule A K) (freeModule A L) n :=
  ⟨tensorLeftCochain A.X f, isALinear_freeModuleCochain A f⟩

theorem freeModuleCochain_δ {K L : Complex.{u, u} R} {n : ℤ} (f : Cochain K L n) :
    moduleHomDifferential _ _ n (n + 1) (freeModuleCochain A f) =
      freeModuleCochain A (δ n (n + 1) f) :=
  Subtype.ext (tensorLeftCochain_δ A.X f)

theorem freeModuleCochain_comp {K L P : Complex.{u, u} R} {n m k : ℤ}
    (f : Cochain K L n) (g : Cochain L P m) (h : n + m = k) :
    freeModuleCochain A (f.comp g h) =
      moduleCochainComp (freeModuleCochain A f) (freeModuleCochain A g) h :=
  Subtype.ext (tensorLeftCochain_comp A.X f g h)

@[simp]
theorem freeModuleCochain_ofHom {K L : Complex.{u, u} R} (f : K ⟶ L) :
    (freeModuleCochain A (Cochain.ofHom f)).val =
      Cochain.ofHom ((freeModuleFunctor A).map f).hom := by
  change tensorLeftCochain A.X (Cochain.ofHom f) = Cochain.ofHom ((𝟙 A.X) ⊗ₘ f)
  rw [id_tensorHom, tensorLeftCochain_ofHom]

theorem freeModuleFunctor_homotopy {K L : Complex.{u, u} R} {f g : K ⟶ L}
    (h : Homotopy f g) :
    ModuleHomotopic ((freeModuleFunctor A).map f) ((freeModuleFunctor A).map g) := by
  refine ⟨freeModuleCochain A (Cochain.ofHomotopy h), ?_⟩
  change δ (-1) 0 (tensorLeftCochain A.X (Cochain.ofHomotopy h)) = _
  have hδ : δ (-1) 0 (tensorLeftCochain A.X (Cochain.ofHomotopy h)) =
      tensorLeftCochain A.X (δ (-1) 0 (Cochain.ofHomotopy h)) := by
    simpa using tensorLeftCochain_δ A.X (Cochain.ofHomotopy h)
  rw [hδ, δ_ofHomotopy]
  change (tensorLeftCochainLinearMap A.X K L 0) (Cochain.ofHom f - Cochain.ofHom g) = _
  rw [LinearMap.map_sub]
  exact congrArg₂ (· - ·) (freeModuleCochain_ofHom A f) (freeModuleCochain_ofHom A g)

end DGAlgebra

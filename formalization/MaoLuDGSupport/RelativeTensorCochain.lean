import MaoLuDGSupport.RelativeTensorCochainBalance

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def relativeTensorRightCochain {M M' : RightModule A} {n : ℤ}
    (f : rightLinearCochains M M' n) (N : LeftModule A) :
    Cochain (relativeTensor M N) (relativeTensor M' N) n :=
  relativeTensorCochainDesc M N ((tensorRightCochain f.val N.X).comp
    (Cochain.ofHom (relativeTensorπ M' N)) (add_zero n))
      (relativeTensorRightCochain_balanced N f)

def relativeTensorLeftCochain (M : RightModule A) {N N' : LeftModule A} {n : ℤ}
    (g : aLinearCochains N N' n) : Cochain (relativeTensor M N) (relativeTensor M N') n :=
  relativeTensorCochainDesc M N ((tensorLeftCochain M.X g.val).comp
    (Cochain.ofHom (relativeTensorπ M N')) (add_zero n))
      (relativeTensorLeftCochain_balanced M g)

@[simp]
theorem relativeTensorπ_rightCochain {M M' : RightModule A} {n : ℤ}
    (f : rightLinearCochains M M' n) (N : LeftModule A) :
    (Cochain.ofHom (relativeTensorπ M N)).comp (relativeTensorRightCochain f N)
      (zero_add n) = (tensorRightCochain f.val N.X).comp
        (Cochain.ofHom (relativeTensorπ M' N)) (add_zero n) :=
  relativeTensorπ_cochainDesc _ _ _ _

@[simp]
theorem relativeTensorπ_leftCochain (M : RightModule A) {N N' : LeftModule A} {n : ℤ}
    (g : aLinearCochains N N' n) :
    (Cochain.ofHom (relativeTensorπ M N)).comp (relativeTensorLeftCochain M g)
      (zero_add n) = (tensorLeftCochain M.X g.val).comp
        (Cochain.ofHom (relativeTensorπ M N')) (add_zero n) :=
  relativeTensorπ_cochainDesc _ _ _ _

theorem relativeTensorRightCochain_differential {M M' : RightModule A} {n : ℤ}
    (f : rightLinearCochains M M' n) (N : LeftModule A) :
    δ n (n + 1) (relativeTensorRightCochain f N) =
      relativeTensorRightCochain (moduleHomDifferential _ _ n (n + 1) f) N := by
  apply relativeTensorCochain_hom_ext M N
  rw [← δ_ofHom_comp, relativeTensorπ_rightCochain, δ_comp_ofHom,
    tensorRightCochain_δ, relativeTensorπ_rightCochain]
  rfl

theorem relativeTensorLeftCochain_differential (M : RightModule A)
    {N N' : LeftModule A} {n : ℤ} (g : aLinearCochains N N' n) :
    δ n (n + 1) (relativeTensorLeftCochain M g) =
      relativeTensorLeftCochain M (moduleHomDifferential _ _ n (n + 1) g) := by
  apply relativeTensorCochain_hom_ext M N
  rw [← δ_ofHom_comp, relativeTensorπ_leftCochain, δ_comp_ofHom,
    tensorLeftCochain_δ, relativeTensorπ_leftCochain]
  rfl

theorem relativeTensorRightCochain_add {M M' : RightModule A} {n : ℤ}
    (f g : rightLinearCochains M M' n) (N : LeftModule A) :
    relativeTensorRightCochain (f + g) N = relativeTensorRightCochain f N +
      relativeTensorRightCochain g N := by
  apply relativeTensorCochain_hom_ext M N
  rw [Cochain.comp_add, relativeTensorπ_rightCochain, relativeTensorπ_rightCochain,
    relativeTensorπ_rightCochain]
  change (tensorRightCochain (f.val + g.val) N.X).comp _ _ = _
  rw [tensorRightCochain_add, Cochain.add_comp]

theorem relativeTensorLeftCochain_add (M : RightModule A) {N N' : LeftModule A} {n : ℤ}
    (f g : aLinearCochains N N' n) :
    relativeTensorLeftCochain M (f + g) = relativeTensorLeftCochain M f +
      relativeTensorLeftCochain M g := by
  apply relativeTensorCochain_hom_ext M N
  rw [Cochain.comp_add, relativeTensorπ_leftCochain, relativeTensorπ_leftCochain,
    relativeTensorπ_leftCochain]
  change (tensorLeftCochain M.X (f.val + g.val)).comp _ _ = _
  rw [tensorLeftCochain_add, Cochain.add_comp]

theorem relativeTensorRightCochain_ofHom {M M' : RightModule A} (f : M ⟶ M')
    (N : LeftModule A) :
    relativeTensorRightCochain (strictMapToModuleCocycle ((rightModuleToOpposite A).map f)).val N =
      Cochain.ofHom (relativeTensorMap f (𝟙 N)) := by
  apply relativeTensorCochain_hom_ext M N
  rw [relativeTensorπ_rightCochain]
  change (tensorRightCochain (Cochain.ofHom f.hom) N.X).comp _ _ = _
  rw [tensorRightCochain_ofHom, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp]
  rw [relativeTensorπ_map]
  simp only [Mod_.id_hom', tensorHom_id]

theorem relativeTensorLeftCochain_ofHom (M : RightModule A) {N N' : LeftModule A}
    (g : N ⟶ N') : relativeTensorLeftCochain M (strictMapToModuleCocycle g).val =
      Cochain.ofHom (relativeTensorMap (𝟙 M) g) := by
  apply relativeTensorCochain_hom_ext M N
  rw [relativeTensorπ_leftCochain]
  change (tensorLeftCochain M.X (Cochain.ofHom g.hom)).comp _ _ = _
  rw [tensorLeftCochain_ofHom, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp]
  rw [relativeTensorπ_map]
  simp only [Bimod.id_hom', id_tensorHom]

end DGAlgebra

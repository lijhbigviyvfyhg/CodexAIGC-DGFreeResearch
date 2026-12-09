import MaoLuDGSupport.RelativeTensorCochain

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem relativeTensorLeftCochain_smul (M : RightModule A) {N N' : LeftModule A} {n : ℤ}
    (r : R) (g : aLinearCochains N N' n) :
    relativeTensorLeftCochain M (r • g) = r • relativeTensorLeftCochain M g := by
  apply relativeTensorCochain_hom_ext M N
  rw [Cochain.comp_smul, relativeTensorπ_leftCochain, relativeTensorπ_leftCochain]
  change (tensorLeftCochain M.X (r • g.val)).comp _ _ = _
  rw [tensorLeftCochain_smul, Cochain.smul_comp]

def relativeTensorLeftCochainLinearMap (M : RightModule A) (N N' : LeftModule A) (n : ℤ) :
    aLinearCochains N N' n →ₗ[R] Cochain (relativeTensor M N) (relativeTensor M N') n where
  toFun := relativeTensorLeftCochain M
  map_add' := relativeTensorLeftCochain_add M
  map_smul' := relativeTensorLeftCochain_smul M

theorem relativeTensorLeftCochain_comp (M : RightModule A) {N N' N'' : LeftModule A}
    {n m k : ℤ} (f : aLinearCochains N N' n) (g : aLinearCochains N' N'' m) (h : n + m = k) :
    relativeTensorLeftCochain M (moduleCochainComp f g h) =
      (relativeTensorLeftCochain M f).comp (relativeTensorLeftCochain M g) h := by
  apply relativeTensorCochain_hom_ext M N
  rw [relativeTensorπ_leftCochain]
  rw [← Cochain.comp_assoc _ _ _ (zero_add n) h (by omega), relativeTensorπ_leftCochain]
  rw [Cochain.comp_assoc _ _ _ (add_zero n) (zero_add m) (by omega), relativeTensorπ_leftCochain,
    ← Cochain.comp_assoc _ _ _ h (add_zero m) (by omega)]
  change (tensorLeftCochain M.X (f.val.comp g.val h)).comp _ _ = _
  rw [tensorLeftCochain_comp]

theorem relativeTensorRightCochain_smul {M M' : RightModule A} {n : ℤ}
    (r : R) (g : rightLinearCochains M M' n) (N : LeftModule A) :
    relativeTensorRightCochain (r • g) N = r • relativeTensorRightCochain g N := by
  apply relativeTensorCochain_hom_ext M N
  rw [Cochain.comp_smul, relativeTensorπ_rightCochain, relativeTensorπ_rightCochain]
  change (tensorRightCochain (r • g.val) N.X).comp _ _ = _
  rw [tensorRightCochain_smul, Cochain.smul_comp]

def relativeTensorRightCochainLinearMap (M M' : RightModule A) (N : LeftModule A) (n : ℤ) :
    rightLinearCochains M M' n →ₗ[R] Cochain (relativeTensor M N) (relativeTensor M' N) n where
  toFun := fun f => relativeTensorRightCochain f N
  map_add' f g := relativeTensorRightCochain_add f g N
  map_smul' r g := relativeTensorRightCochain_smul r g N

theorem relativeTensorRightCochain_comp {M M' M'' : RightModule A} (N : LeftModule A)
    {n m k : ℤ} (f : rightLinearCochains M M' n) (g : rightLinearCochains M' M'' m)
    (h : n + m = k) :
    relativeTensorRightCochain (moduleCochainComp f g h) N =
      (relativeTensorRightCochain f N).comp (relativeTensorRightCochain g N) h := by
  apply relativeTensorCochain_hom_ext M N
  rw [relativeTensorπ_rightCochain]
  rw [← Cochain.comp_assoc _ _ _ (zero_add n) h (by omega), relativeTensorπ_rightCochain]
  rw [Cochain.comp_assoc _ _ _ (add_zero n) (zero_add m) (by omega), relativeTensorπ_rightCochain,
    ← Cochain.comp_assoc _ _ _ h (add_zero m) (by omega)]
  change (tensorRightCochain (f.val.comp g.val h) N.X).comp _ _ = _
  rw [tensorRightCochain_comp]

end DGAlgebra

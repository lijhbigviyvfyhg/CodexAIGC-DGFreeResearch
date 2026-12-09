import MaoLuDGSupport.RelativeTensorCochain
import DGAlgebra.TensorCochainInterchange

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem tensorLeftCochain_naturality {K L M N : Complex.{u,u} R} (f : K ⟶ L)
    {n : ℤ} (g : Cochain M N n) :
    (Cochain.ofHom (f ▷ M)).comp (tensorLeftCochain L g) (zero_add n) =
      (tensorLeftCochain K g).comp (Cochain.ofHom (f ▷ N)) (add_zero n) := by
  have h := tensorCochain_interchange (Cochain.ofHom f) g (zero_add n)
  simpa only [tensorRightCochain_ofHom, mul_zero, Int.negOnePow_zero, one_smul] using h

theorem relativeTensorLeftCochain_naturality {M M' : RightModule A} (f : M ⟶ M')
    {N N' : LeftModule A} {n : ℤ} (g : aLinearCochains N N' n) :
    (Cochain.ofHom (relativeTensorMap f (𝟙 N))).comp (relativeTensorLeftCochain M' g) (zero_add n) =
      (relativeTensorLeftCochain M g).comp (Cochain.ofHom (relativeTensorMap f (𝟙 N'))) (add_zero n) := by
  have hm (T : LeftModule A) :
      (Cochain.ofHom (relativeTensorπ M T)).comp
        (Cochain.ofHom (relativeTensorMap f (𝟙 T))) (zero_add 0) =
      (Cochain.ofHom (f.hom ▷ T.X)).comp (Cochain.ofHom (relativeTensorπ M' T)) (zero_add 0) := by
    rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, relativeTensorπ_map]
    simp only [Mod_.id_hom', tensorHom_id]
  apply relativeTensorCochain_hom_ext M N
  calc
    (Cochain.ofHom (relativeTensorπ M N)).comp
        ((Cochain.ofHom (relativeTensorMap f (𝟙 N))).comp (relativeTensorLeftCochain M' g) (zero_add n))
        (zero_add n) =
      ((Cochain.ofHom (f.hom ▷ N.X)).comp (tensorLeftCochain M'.X g.val) (zero_add n)).comp
        (Cochain.ofHom (relativeTensorπ M' N')) (add_zero n) := by
          rw [← Cochain.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), hm,
            Cochain.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), relativeTensorπ_leftCochain,
            ← Cochain.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)]
    _ = ((tensorLeftCochain M.X g.val).comp (Cochain.ofHom (f.hom ▷ N'.X)) (add_zero n)).comp
        (Cochain.ofHom (relativeTensorπ M' N')) (add_zero n) :=
      congrArg (fun c : Cochain (M.X ⊗ N.X) (M'.X ⊗ N'.X) n =>
        c.comp (Cochain.ofHom (relativeTensorπ M' N')) (add_zero n))
        (tensorLeftCochain_naturality f.hom g.val)
    _ = (Cochain.ofHom (relativeTensorπ M N)).comp
        ((relativeTensorLeftCochain M g).comp (Cochain.ofHom (relativeTensorMap f (𝟙 N'))) (add_zero n))
        (zero_add n) := by
          rw [Cochain.comp_assoc _ _ _ (add_zero n) (zero_add 0) (by omega), ← hm N',
            ← Cochain.comp_assoc _ _ _ (add_zero n) (zero_add 0) (by omega),
            ← relativeTensorπ_leftCochain M g,
            Cochain.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)]

end DGAlgebra

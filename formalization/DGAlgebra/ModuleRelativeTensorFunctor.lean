import DGAlgebra.ModuleRelativeTensor
import DGAlgebra.BalancedTensorMap
import DGAlgebra.InternalModuleBimod

universe u
set_option maxHeartbeats 1500000
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def relativeTensorMap {M M' : RightModule A} {N N' : LeftModule A}
    (f : M ⟶ M') (g : N ⟶ N') : relativeTensor M N ⟶ relativeTensor M' N' :=
  balancedTensorWhiskerRight f (InternalModule.toBimodObj A N) ≫
    balancedTensorWhiskerLeft M' ((InternalModule.toBimod A).map g)

@[reassoc (attr := simp)]
theorem relativeTensorπ_map {M M' : RightModule A} {N N' : LeftModule A}
    (f : M ⟶ M') (g : N ⟶ N') :
    relativeTensorπ M N ≫ relativeTensorMap f g =
      (f.hom ⊗ₘ g.hom) ≫ relativeTensorπ M' N' := by
  change coequalizer.π _ _ ≫ (balancedTensorWhiskerRight f (InternalModule.toBimodObj A N) ≫
    balancedTensorWhiskerLeft M' ((InternalModule.toBimod A).map g)) = _
  rw [← Category.assoc, balancedTensorWhiskerRight_π, Category.assoc,
    balancedTensorWhiskerLeft_π]
  change f.hom ▷ N.X ≫ M'.X ◁ g.hom ≫ relativeTensorπ M' N' = _
  rw [← Category.assoc, ← tensorHom_def]

@[simp]
theorem relativeTensorMap_id (M : RightModule A) (N : LeftModule A) :
    relativeTensorMap (𝟙 M) (𝟙 N) = 𝟙 (relativeTensor M N) := by
  apply relativeTensor_hom_ext M N
  rw [relativeTensorπ_map]
  change (𝟙 M.X ⊗ₘ 𝟙 N.X) ≫ relativeTensorπ M N = relativeTensorπ M N ≫ 𝟙 _
  simp

@[simp]
theorem relativeTensorMap_comp {M₁ M₂ M₃ : RightModule A} {N₁ N₂ N₃ : LeftModule A}
    (f : M₁ ⟶ M₂) (f' : M₂ ⟶ M₃) (g : N₁ ⟶ N₂) (g' : N₂ ⟶ N₃) :
    relativeTensorMap (f ≫ f') (g ≫ g') = relativeTensorMap f g ≫ relativeTensorMap f' g' := by
  apply relativeTensor_hom_ext M₁ N₁
  simp only [relativeTensorπ_map, relativeTensorπ_map_assoc,
    Bimod.comp_hom', Mod_.comp_hom', tensor_comp, Category.assoc]

def relativeTensorCovariant (M : RightModule A) : LeftModule A ⥤ Complex.{u, u} R where
  obj N := relativeTensor M N
  map g := relativeTensorMap (𝟙 M) g
  map_id N := relativeTensorMap_id M N
  map_comp g g' := by
    simpa only [Category.comp_id] using relativeTensorMap_comp (𝟙 M) (𝟙 M) g g'

def relativeTensorFunctor (A : Algebra R) : RightModule A ⥤ LeftModule A ⥤ Complex.{u, u} R where
  obj := relativeTensorCovariant
  map f := {
    app N := relativeTensorMap f (𝟙 N)
    naturality := by
      intro N N' g
      change relativeTensorMap (𝟙 _) g ≫ relativeTensorMap f (𝟙 _) =
        relativeTensorMap f (𝟙 _) ≫ relativeTensorMap (𝟙 _) g
      rw [← relativeTensorMap_comp, ← relativeTensorMap_comp]
      simp only [Category.id_comp, Category.comp_id] }
  map_id M := by
    apply NatTrans.ext
    funext N
    exact relativeTensorMap_id M N
  map_comp f f' := by
    apply NatTrans.ext
    funext N
    simpa only [Category.comp_id] using relativeTensorMap_comp f f' (𝟙 N) (𝟙 N)

end DGAlgebra

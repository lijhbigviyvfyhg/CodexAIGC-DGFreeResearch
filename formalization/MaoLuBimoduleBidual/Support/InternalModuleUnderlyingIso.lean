import MaoLuBimoduleBidual.Support.InternalModuleMonoFactorization

universe u v
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [Mon_Class A]

def isoOfUnderlyingIsIso {M N : Mod_ C A} (f : M ⟶ N) [IsIso f.hom] : M ≅ N where
  hom := f
  inv := homOfCompMono f (𝟙 N) (inv f.hom) (by
    change inv f.hom ≫ f.hom = 𝟙 N.X
    exact (asIso f.hom).inv_hom_id)
  hom_inv_id := by
    apply Mod_.hom_ext
    change f.hom ≫ inv f.hom = 𝟙 M.X
    exact (asIso f.hom).hom_inv_id
  inv_hom_id := by
    apply Mod_.hom_ext
    change inv f.hom ≫ f.hom = 𝟙 N.X
    exact (asIso f.hom).inv_hom_id

theorem isIso_of_underlyingIsIso {M N : Mod_ C A} (f : M ⟶ N) [IsIso f.hom] : IsIso f :=
  (isoOfUnderlyingIsIso f).isIso_hom

end DGAlgebra.InternalModule

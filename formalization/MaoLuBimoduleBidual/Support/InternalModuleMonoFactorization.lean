import DGAlgebra.ModuleTensor

universe u v
open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [Mon_Class A]

def homOfCompMono {M N P : Mod_ C A} (ι : N ⟶ P) [Mono ι.hom] (g : M ⟶ P)
    (f : M.X ⟶ N.X) (hf : f ≫ ι.hom = g.hom) : M ⟶ N :=
  Mod_.Hom.mk' f (by
    apply (cancel_mono ι.hom).1
    change (γ[A,M.X] ≫ f) ≫ ι.hom = (A ◁ f ≫ γ[A,N.X]) ≫ ι.hom
    rw [Category.assoc, hf, IsMod_Hom.smul_hom (A := A) (f := g.hom),
      Category.assoc, IsMod_Hom.smul_hom (A := A) (f := ι.hom)]
    change A ◁ g.hom ≫ γ[A,P.X] = A ◁ f ≫ A ◁ ι.hom ≫ γ[A,P.X]
    rw [← whiskerLeft_comp_assoc, hf])

theorem homOfCompMono_comp {M N P : Mod_ C A} (ι : N ⟶ P) [Mono ι.hom] (g : M ⟶ P)
    (f : M.X ⟶ N.X) (hf : f ≫ ι.hom = g.hom) : homOfCompMono ι g f hf ≫ ι = g := by
  apply Mod_.hom_ext
  exact hf

end DGAlgebra.InternalModule

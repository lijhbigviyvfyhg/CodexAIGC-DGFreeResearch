import MaoLuKoszulFunctors.RestrictionIsoModels
import MaoLuKoszulFunctors.RegularHomEvaluation

namespace MaoLuKoszulGenerators
open CategoryTheory MonoidalCategory DGAlgebra MaoLuKoszulFunctors
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def regularRestrictionMap (f : A ⟶ B) :
    regularModule A ⟶ (restrictScalars f).obj (regularModule B) :=
  Mod_.Hom.mk' f.hom (by
    change μ[A.X] ≫ f.hom = A.X ◁ f.hom ≫ (f.hom ▷ B.X) ≫ μ[B.X]
    simpa only [tensorHom_def',Category.assoc] using (IsMon_Hom.mul_hom f.hom))

theorem regularRestrictionMap_hom (f : A ⟶ B) : (regularRestrictionMap f).hom = f.hom := rfl

def regularRestrictionIso (e : A ≅ B) :
    regularModule A ≅ (restrictScalars e.hom).obj (regularModule B) := by
  letI : IsIso (regularRestrictionMap e.hom).hom := by
    rw [regularRestrictionMap_hom]
    exact inferInstanceAs (IsIso ((forgetAlgebra R).map e.hom))
  exact moduleIsoOfUnderlying (regularRestrictionMap e.hom)

end
end MaoLuKoszulGenerators

import MaoLuDGSupport.ComplexSymmetric
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon_
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! The graded opposite algebra, using the Koszul braiding on cochain complexes. -/

universe u
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped Mon_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def oppositeAlgebraFunctor : Algebra R ⥤ Algebra R :=
  (Mon_Class.mopEquiv (Complex.{u, u} R)).functor ⋙
    (unmopFunctor (Complex.{u, u} R)).mapMon

def oppositeAlgebra (A : Algebra R) : Algebra R := (oppositeAlgebraFunctor (R := R)).obj A

theorem oppositeAlgebra_X (A : Algebra R) : (oppositeAlgebra A).X = A.X := rfl

theorem oppositeAlgebra_mul (A : Algebra R) :
    μ[(oppositeAlgebra A).X] = (β_ A.X A.X).hom ≫ μ[A.X] := rfl

theorem oppositeAlgebra_one (A : Algebra R) : η[(oppositeAlgebra A).X] = η[A.X] :=
  Category.id_comp _

theorem oppositeAlgebra_map_hom {A B : Algebra R} (f : A ⟶ B) :
    ((oppositeAlgebraFunctor (R := R)).map f).hom = f.hom := rfl

@[reassoc]
theorem oppositeAlgebra_mul_component (A : Algebra R) (i j q : ℤ) (h : i + j = q) :
    HomologicalComplex.ιTensorObj A.X A.X i j q h ≫ (μ[(oppositeAlgebra A).X]).f q =
      (i * j).negOnePow • ((β_ (A.X.X i) (A.X.X j)).hom ≫
        HomologicalComplex.ιTensorObj A.X A.X j i q (by omega) ≫ (μ[A.X]).f q) := by
  rw [oppositeAlgebra_mul]
  change HomologicalComplex.ιTensorObj A.X A.X i j q h ≫
    ((complexKoszulBraidingHom A.X A.X).f q ≫ (μ[A.X]).f q) = _
  rw [ι_complexKoszulBraidingHom_assoc]
  rw [Linear.units_smul_comp, Category.assoc]

theorem oppositeAlgebraTwice_mul (A : Algebra R) :
    μ[(oppositeAlgebra (oppositeAlgebra A)).X] = μ[A.X] := by
  rw [oppositeAlgebra_mul, oppositeAlgebra_mul]
  change complexKoszulBraidingHom A.X A.X ≫ complexKoszulBraidingHom A.X A.X ≫ μ[A.X] = μ[A.X]
  rw [← Category.assoc, complexKoszulBraidingHom_comp, Category.id_comp]

def oppositeAlgebraTwiceIso (A : Algebra R) : oppositeAlgebra (oppositeAlgebra A) ≅ A := by
  refine Mon_.mkIso (Iso.refl A.X) ?_ ?_
  · change η[(oppositeAlgebra (oppositeAlgebra A)).X] ≫ 𝟙 A.X = η[A.X]
    exact (Category.comp_id _).trans
      ((oppositeAlgebra_one (oppositeAlgebra A)).trans (oppositeAlgebra_one A))
  · change μ[(oppositeAlgebra (oppositeAlgebra A)).X] ≫ 𝟙 A.X = (𝟙 A.X ⊗ₘ 𝟙 A.X) ≫ μ[A.X]
    calc
      _ = μ[(oppositeAlgebra (oppositeAlgebra A)).X] := Category.comp_id _
      _ = μ[A.X] := oppositeAlgebraTwice_mul A
      _ = _ := by
        rw [tensorHom_id, id_whiskerRight]
        exact (Category.id_comp _).symm

def oppositeAlgebraTwiceNatIso :
    oppositeAlgebraFunctor (R := R) ⋙ oppositeAlgebraFunctor ≅ 𝟭 (Algebra R) :=
  NatIso.ofComponents oppositeAlgebraTwiceIso (by
    intro A B f
    apply (Mon_.forget (Complex.{u, u} R)).map_injective
    change f.hom ≫ 𝟙 B.X = 𝟙 A.X ≫ f.hom
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

def oppositeAlgebraEquivalence : Algebra R ≌ Algebra R where
  functor := oppositeAlgebraFunctor
  inverse := oppositeAlgebraFunctor
  unitIso := oppositeAlgebraTwiceNatIso.symm
  counitIso := oppositeAlgebraTwiceNatIso
  functor_unitIso_comp A := by
    apply (Mon_.forget (Complex.{u, u} R)).map_injective
    change 𝟙 A.X ≫ 𝟙 A.X = 𝟙 A.X
    exact Category.id_comp _

end DGAlgebra

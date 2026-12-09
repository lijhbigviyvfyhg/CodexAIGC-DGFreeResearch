import MaoLuBimod.Braiding
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon_

namespace MaoLuBimod
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

/-- The opposite DG algebra, with its genuine signed braided product. -/
def opposite (A : DGAlgebra.Algebra R) : DGAlgebra.Algebra R :=
  (Functor.mapMon (unmopFunctor (DGAlgebra.Complex R))).obj
    ((Mon_Class.mopEquiv (DGAlgebra.Complex R)).functor.obj A)

@[simp] theorem opposite_X (A : DGAlgebra.Algebra R) : (opposite A).X=A.X := rfl

@[simp] theorem opposite_one (A : DGAlgebra.Algebra R) :
    η[(opposite A).X]=η[A.X] := by
  change 𝟙 _ ≫ η[A.X]=_
  exact Category.id_comp _

@[simp] theorem opposite_mul (A : DGAlgebra.Algebra R) :
    μ[(opposite A).X]=(β_ A.X A.X).hom ≫ μ[A.X] := rfl

/-- The enveloping DG algebra for an `(A,B)`-bimodule. -/
def enveloping (A B : DGAlgebra.Algebra R) : DGAlgebra.Algebra R := A ⊗ opposite B

@[simp] theorem tensor_algebra_X (A B : DGAlgebra.Algebra R) :
    (A ⊗ B).X=A.X ⊗ B.X := rfl

@[simp] theorem enveloping_X (A B : DGAlgebra.Algebra R) :
    (enveloping A B).X=A.X ⊗ B.X := rfl

def oppositeFunctor : DGAlgebra.Algebra R ⥤ DGAlgebra.Algebra R :=
  (Mon_Class.mopEquiv (DGAlgebra.Complex R)).functor ⋙
    Functor.mapMon (unmopFunctor (DGAlgebra.Complex R))

@[simp] theorem oppositeFunctor_obj (A : DGAlgebra.Algebra R) :
    (oppositeFunctor (R:=R)).obj A=opposite A := rfl

@[simp] theorem oppositeFunctor_map_hom {A B : DGAlgebra.Algebra R} (f : A ⟶ B) :
    ((oppositeFunctor (R:=R)).map f).hom=f.hom := rfl

def oppositeInvolution (A : DGAlgebra.Algebra R) : opposite (opposite A) ≅ A :=
  Mon_.mkIso (Iso.refl A.X)
    (by change η[(opposite (opposite A)).X] ≫ 𝟙 A.X=η[A.X]
        rw [opposite_one,opposite_one]
        exact Category.comp_id _)
    (by change μ[(opposite (opposite A)).X] ≫ 𝟙 A.X=(𝟙 A.X ⊗ₘ 𝟙 A.X) ≫ μ[A.X]
        change (braidMap A.X A.X ≫ (braidMap A.X A.X ≫ μ[A.X])) ≫ 𝟙 A.X =
          (𝟙 A.X ⊗ₘ 𝟙 A.X) ≫ μ[A.X]
        rw [Category.comp_id,tensorHom_id,id_whiskerRight,Category.id_comp,← Category.assoc,
          braidMap_involutive,Category.id_comp])

def mulElem (A : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a : A.X.X i) (b : A.X.X j) : A.X.X q :=
  (DGAlgebra.multiplication A).f q (tmul A.X A.X i j q h a b)

theorem opposite_mulElem (A : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a : A.X.X i) (b : A.X.X j) :
    mulElem (opposite A) i j q h a b=(i*j).negOnePow • mulElem A j i q (by omega) b a := by
  change (μ[(opposite A).X]).f q (tmul A.X A.X i j q h a b)=_
  rw [opposite_mul]
  change (μ[A.X]).f q ((braidMap A.X A.X).f q (tmul A.X A.X i j q h a b))=_
  rw [braidMap_tmul,module_map_units]
  rfl

end
end MaoLuBimod

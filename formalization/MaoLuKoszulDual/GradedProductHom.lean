import MaoLuKoszulDual.ConstantProduct

namespace MaoLuKoszulDual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuExt
noncomputable section
variable {R : Type} [CommRing R]

theorem tensorHom_component {K K' L L' : Complex R} (f : K ⟶ K') (g : L ⟶ L')
    (i j q : ℤ) (h : i+j=q) :
    ιTensorObj K L i j q h ≫ (f ⊗ₘ g).f q=
      (f.f i ⊗ₘ g.f j) ≫ ιTensorObj K' L' i j q h := by
  change ιTensorObj K L i j q h ≫ (mapBifunctorMap f g (curriedTensor (ModuleCat R)) (ComplexShape.up ℤ)).f q=_
  rw [ι_mapBifunctorMap]
  change (f.f i ▷ L.X j) ≫ (K'.X i ◁ g.f j) ≫ ιTensorObj K' L' i j q h=_
  rw [← Category.assoc,← MonoidalCategory.tensorHom_def]

structure GradedProductHom {K L : Complex R} (P : GradedProduct K) (Q : GradedProduct L) where
  hom : K ⟶ L
  unit : P.unit ≫ hom=Q.unit
  component (i j q : ℤ) (h : i+j=q) :
    P.component i j q h ≫ hom.f q=(hom.f i ⊗ₘ hom.f j) ≫ Q.component i j q h

namespace GradedProductHom
variable {K L : Complex R} {P : GradedProduct K} {Q : GradedProduct L} (f : GradedProductHom P Q)

theorem mul_hom : P.multiplication ≫ f.hom=(f.hom ⊗ₘ f.hom) ≫ Q.multiplication := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply mapBifunctor.hom_ext (K₁:=K) (K₂:=K) (F:=curriedTensor (ModuleCat R)) (c:=ComplexShape.up ℤ)
  intro i j h
  change i+j=q at h
  simp only [HomologicalComplex.comp_f]
  rw [← Category.assoc,P.ι_multiplication,← Category.assoc,tensorHom_component,
    Category.assoc,Q.ι_multiplication]
  exact f.component i j q h

def toAlgebraHom : P.toAlgebra ⟶ Q.toAlgebra where
  hom := f.hom
  is_mon_hom := {
    one_hom := f.unit
    mul_hom := f.mul_hom }

end GradedProductHom
end
end MaoLuKoszulDual

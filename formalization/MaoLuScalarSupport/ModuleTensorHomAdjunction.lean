import MaoLuScalarSupport.ModuleTensorUncurry
import MaoLuDGSupport.AdjunctionLinear

universe u
open CategoryTheory MonoidalCategory HomologicalComplex BraidedCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

theorem complexLeftUncurry_precomp {K S T N : Complex.{u,u} R}
    (f : S ⟶ T) (g : T ⟶ linearHomComplex K N) :
    complexLeftUncurry (f ≫ g) = K ◁ f ≫ complexLeftUncurry g := by
  unfold complexLeftUncurry complexUncurry
  rw [comp_whiskerRight]
  simp only [Category.assoc]
  rw [← braiding_naturality_right_assoc]

theorem complexLeftCurry_postcomp {M T N P : Complex.{u,u} R}
    (f : M ⊗ T ⟶ N) (g : N ⟶ P) :
    complexLeftCurry (f ≫ g) = complexLeftCurry f ≫ linearHomPostcomp M g := by
  unfold complexLeftCurry
  rw [← Category.assoc, complexCurry_postcomp]

variable {A : Algebra R} (M : LeftModule A)

def moduleTensorHomEquiv (T : Complex.{u,u} R) (N : LeftModule A) :
    (InternalModule.rightTensor M T ⟶ N) ≃ (T ⟶ moduleHomComplex M N) where
  toFun := moduleTensorCurry
  invFun := moduleTensorUncurry
  left_inv := moduleTensorUncurry_curry
  right_inv := moduleTensorCurry_uncurry

def moduleTensorHomAdjunction : InternalModule.tensorArgumentFunctor M ⊣ moduleHomCovariant M :=
  Adjunction.mkOfHomEquiv {
    homEquiv := moduleTensorHomEquiv M
    homEquiv_naturality_left_symm := by
      intro S T N f g
      apply Mod_.hom_ext
      change complexLeftUncurry ((f ≫ g) ≫ moduleHomComplexInclusion M N) =
        ((𝟙 M.X) ⊗ₘ f) ≫ complexLeftUncurry (g ≫ moduleHomComplexInclusion M N)
      rw [id_tensorHom, Category.assoc, complexLeftUncurry_precomp]
    homEquiv_naturality_right := by
      intro T N N' f g
      apply HomologicalComplex.Hom.ext
      funext j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      apply Subtype.ext
      have h := congrArg (fun k : T ⟶ linearHomComplex M.X N'.X => k.f j t)
        (complexLeftCurry_postcomp f.hom g.hom)
      exact h }

def moduleTensorHomLinearEquiv (T : Complex.{u,u} R) (N : LeftModule A) :
    (InternalModule.rightTensor M T ⟶ N) ≃ₗ[R] (T ⟶ moduleHomComplex M N) :=
  adjunctionHomLinearEquiv R (moduleTensorHomAdjunction M) T N

instance moduleHomCovariant_isRightAdjoint : (moduleHomCovariant M).IsRightAdjoint :=
  (moduleTensorHomAdjunction M).isRightAdjoint

end DGAlgebra

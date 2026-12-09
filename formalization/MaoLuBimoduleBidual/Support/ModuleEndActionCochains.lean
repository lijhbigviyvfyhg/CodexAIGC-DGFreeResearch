import MaoLuBimoduleBidual.Support.EnrichedEndMap

/-! A DG functor preserves homogeneous intertwiners of endomorphism algebra actions. -/

universe u
open CategoryTheory
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B C : Algebra R}

def IsEndActionLinear {M N : LeftModule A} (κ : C ⟶ moduleEndAlgebra M)
    (σ : C ⟶ moduleEndAlgebra N) {n : ℤ} (f : aLinearCochains M N n) : Prop :=
  ∀ (i t : ℤ) (h : i + n = t) (c : C.X.X i),
    moduleCochainComp (κ.hom.f i c) f h =
      (n * i).negOnePow • moduleCochainComp f (σ.hom.f i c) (by omega)

namespace ModuleDGFunctorToModule
variable (F : ModuleDGFunctorToModule A B)

theorem isEndActionLinear_map {M N : LeftModule A} (κ : C ⟶ moduleEndAlgebra M)
    (σ : C ⟶ moduleEndAlgebra N) {n : ℤ} (f : aLinearCochains M N n) (hf : IsEndActionLinear κ σ f) :
    IsEndActionLinear (κ ≫ F.endAlgebraMap M) (σ ≫ F.endAlgebraMap N) (F.map f) := by
  intro i t h c
  change moduleCochainComp (F.map (κ.hom.f i c)) (F.map f) h =
    (n * i).negOnePow • moduleCochainComp (F.map f) (F.map (σ.hom.f i c)) (by omega)
  have hc := congrArg (F.mapCochain M N t) (hf i t h c)
  have hs : F.mapCochain M N t
      ((n * i).negOnePow • moduleCochainComp f (σ.hom.f i c) (show n + i = t by omega)) =
    (n * i).negOnePow • F.mapCochain M N t (moduleCochainComp f (σ.hom.f i c) (show n + i = t by omega)) :=
    (F.mapCochain M N t).toAddMonoidHom.map_zsmul _ ((n * i).negOnePow : ℤ)
  exact (F.map_comp (κ.hom.f i c) f h).symm.trans ((hc.trans hs).trans
    (congrArg (fun z : aLinearCochains (F.toFunctor.obj M) (F.toFunctor.obj N) t =>
      (n * i).negOnePow • z) (F.map_comp f (σ.hom.f i c) (show n + i = t by omega))))

end ModuleDGFunctorToModule
end DGAlgebra

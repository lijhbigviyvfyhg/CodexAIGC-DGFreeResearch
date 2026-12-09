import MaoLuPicardTransport

namespace MaoLuQuasiIsoPicard
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open MaoLuScalar
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem extensionUnit_flat_quasiIso (f : A ⟶ B) (hf : QuasiIso f.hom)
    (P : LeftModule A) (hP : IsKFlat P) : IsQuasiIso (extensionUnit f P) := by
  letI : HasDerivedCategory.{u+1} (ModuleCat.{u} R) := HasDerivedCategory.standard _
  have ht : QuasiIso (relativeTensorMap (rightScalarMap f) (𝟙 P)) :=
    relativeTensorMap_quasiIso_of_left_flat _ _ hf (inferInstanceAs (QuasiIso (𝟙 P.X))) hP hP
  change QuasiIso (extensionUnit f P).hom
  rw [extensionUnit_tensor_formula]
  letI := ht
  exact DGAlgebra.quasiIso_comp _ _

def flatScalarApproximation (f : A ⟶ B) {P : LeftModule A} {N : LeftModule B}
    (q : P ⟶ (restrictScalars f).obj N) : extendObj f P ⟶ N :=
  extendMap f q ≫ extensionCounit f N

theorem flatScalarApproximation_unit (f : A ⟶ B) {P : LeftModule A} {N : LeftModule B}
    (q : P ⟶ (restrictScalars f).obj N) :
    extensionUnit f P ≫ (restrictScalars f).map (flatScalarApproximation f q)=q := by
  change extensionUnit f P ≫
    (restrictScalars f).map (extendMap f q ≫ extensionCounit f N)=_
  rw [CategoryTheory.Functor.map_comp,←Category.assoc,←extensionUnit_naturality,Category.assoc]
  apply Mod_.hom_ext
  change q.hom ≫ ((extensionUnit f ((restrictScalars f).obj N)).hom ≫ (extensionCounit f N).hom)=_
  rw [extensionUnit_hom,extensionUnit_counit]
  exact Category.comp_id _

theorem flatScalarApproximation_quasiIso (f : A ⟶ B) (hf : QuasiIso f.hom)
    {P : LeftModule A} {N : LeftModule B} (q : P ⟶ (restrictScalars f).obj N)
    (hP : IsKFlat P) (hq : IsQuasiIso q) : IsQuasiIso (flatScalarApproximation f q) := by
  haveI : QuasiIso (extensionUnit f P).hom := extensionUnit_flat_quasiIso f hf P hP
  haveI : QuasiIso ((extensionUnit f P).hom ≫ (flatScalarApproximation f q).hom) := by
    have he := congrArg (fun g => g.hom) (flatScalarApproximation_unit f q)
    change (extensionUnit f P).hom ≫ (flatScalarApproximation f q).hom=q.hom at he
    rw [he]
    exact hq
  exact _root_.quasiIso_of_comp_left (extensionUnit f P).hom (flatScalarApproximation f q).hom

theorem tensorMap_quasiIso_of_leftKFlat {A B C : DGAlgebra.Algebra R}
    {M M' : Bimod A B} {N N' : Bimod B C} (f : M ⟶ M') (g : N ⟶ N')
    (hf : QuasiIso f.hom) (hg : QuasiIso g.hom)
    (hN : IsKFlat ((MaoLuBimod.forgetRightAction B C).obj N))
    (hN' : IsKFlat ((MaoLuBimod.forgetRightAction B C).obj N')) :
    QuasiIso (MaoLuDerivedTensor.tensorMap f g).hom := by
  letI : HasDerivedCategory.{u+1} (ModuleCat.{u} R) := HasDerivedCategory.standard _
  rw [MaoLuDerivedTensor.underlyingTensorMap]
  exact relativeTensorMap_quasiIso_of_left_flat _ _ hf hg hN hN'

end
end MaoLuQuasiIsoPicard

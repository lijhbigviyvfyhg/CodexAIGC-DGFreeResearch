import MaoLuTensorShift.RelativeInterchange

namespace MaoLuTensorShift
open CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem relativeTensorLeftCochain_naturality_right {M M' : RightModule A}
    (f : M⟶M') {N N' : LeftModule A} {n : ℤ} (g : aLinearCochains N N' n) :
    (Cochain.ofHom (relativeTensorMap f (𝟙 N))).comp (relativeTensorLeftCochain M' g) (zero_add n)=
      (relativeTensorLeftCochain M g).comp (Cochain.ofHom (relativeTensorMap f (𝟙 N'))) (add_zero n) := by
  have h := relativeTensorCochain_interchange
    (strictMapToModuleCocycle ((rightModuleToOpposite A).map f)).val g (zero_add n)
  simpa only [mul_zero,Int.negOnePow_zero,one_smul,relativeTensorRightCochain_ofHom] using h

theorem relativeTensorShiftHom_naturality_right {M M' : RightModule A}
    (f : M⟶M') (N : LeftModule A) (n : ℤ) :
    relativeTensorMap f (𝟙 (shiftModule N n))≫(relativeTensorDGFunctor M').shiftHom N n=
      (relativeTensorDGFunctor M).shiftHom N n≫(relativeTensorMap f (𝟙 N))⟦n⟧' := by
  apply HomologicalComplex.Hom.ext
  funext p
  have h := relativeTensorLeftCochain_naturality_right f (moduleTranslationInv N n)
  have hv := Cochain.congr_v h p (p+n) rfl
  rw [Cochain.zero_cochain_comp_v,Cochain.comp_zero_cochain_v,Cochain.ofHom_v,Cochain.ofHom_v] at hv
  change (relativeTensorMap f (𝟙 (shiftModule N n))).f p≫((relativeTensorDGFunctor M').shiftHom N n).f p=
    ((relativeTensorDGFunctor M).shiftHom N n).f p≫(relativeTensorMap f (𝟙 N)).f (p+n)
  rw [ModuleDGFunctor.shiftHom_f,ModuleDGFunctor.shiftHom_f]
  exact hv

end
end MaoLuTensorShift

import MaoLuTensorAction.Support.BimoduleHomComplex
import DGAlgebra.ModuleHomNaturality

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleHomotopyHomLinearEquiv (p : Bimod B A) (M : LeftModule A) (N : LeftModule B) :
    ((toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj ((bimoduleHomModuleFunctor p).obj N)) ≃ₗ[R]
      ((toModuleHomotopy B).obj ((bimoduleTensorModuleFunctor p).obj M) ⟶ (toModuleHomotopy B).obj N) :=
  (nativeModuleZeroCohomologyLinearEquivHomotopy M ((bimoduleHomModuleFunctor p).obj N)).symm.trans
    (((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).mapIso
      (bimoduleHomComplexIso p M N)).toLinearEquiv.trans
        (nativeModuleZeroCohomologyLinearEquivHomotopy ((bimoduleTensorModuleFunctor p).obj M) N))

theorem bimoduleHomotopyHomLinearEquiv_precomp (p : Bimod B A) {M M' : LeftModule A}
    (f : M' ⟶ M) (N : LeftModule B)
    (x : (toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj ((bimoduleHomModuleFunctor p).obj N)) :
    bimoduleHomotopyHomLinearEquiv p M' N ((toModuleHomotopy A).map f ≫ x) =
      (toModuleHomotopy B).map ((bimoduleTensorModuleFunctor p).map f) ≫
        bimoduleHomotopyHomLinearEquiv p M N x := by
  let e := nativeModuleZeroCohomologyLinearEquivHomotopy M ((bimoduleHomModuleFunctor p).obj N)
  let e' := nativeModuleZeroCohomologyLinearEquivHomotopy M' ((bimoduleHomModuleFunctor p).obj N)
  have ha : e'.symm ((toModuleHomotopy A).map f ≫ x) =
      homologyMap (moduleHomPrecomp f ((bimoduleHomModuleFunctor p).obj N)) 0 (e.symm x) := by
    apply e'.injective
    rw [e'.apply_symm_apply, nativeModuleZeroCohomologyEquivHomotopy_precomp, e.apply_symm_apply]
  change nativeModuleZeroCohomologyLinearEquivHomotopy ((bimoduleTensorModuleFunctor p).obj M') N
    (homologyMap (bimoduleHomComplexIso p M' N).hom 0
      (e'.symm ((toModuleHomotopy A).map f ≫ x))) = _
  rw [ha]
  have h := congrArg (fun k : moduleHomComplex M ((bimoduleHomModuleFunctor p).obj N) ⟶
      moduleHomComplex ((bimoduleTensorModuleFunctor p).obj M') N => homologyMap k 0 (e.symm x))
    (bimoduleHomComplexIso_precomp p f N)
  simp only [homologyMap_comp, ModuleCat.comp_apply] at h
  rw [h, nativeModuleZeroCohomologyEquivHomotopy_precomp]
  rfl

theorem bimoduleHomotopyHomLinearEquiv_postcomp (p : Bimod B A) (M : LeftModule A)
    {N N' : LeftModule B} (g : N ⟶ N')
    (x : (toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj ((bimoduleHomModuleFunctor p).obj N)) :
    bimoduleHomotopyHomLinearEquiv p M N'
        (x ≫ (toModuleHomotopy A).map ((bimoduleHomModuleFunctor p).map g)) =
      bimoduleHomotopyHomLinearEquiv p M N x ≫ (toModuleHomotopy B).map g := by
  let e := nativeModuleZeroCohomologyLinearEquivHomotopy M ((bimoduleHomModuleFunctor p).obj N)
  let e' := nativeModuleZeroCohomologyLinearEquivHomotopy M ((bimoduleHomModuleFunctor p).obj N')
  have ha : e'.symm (x ≫ (toModuleHomotopy A).map ((bimoduleHomModuleFunctor p).map g)) =
      homologyMap (moduleHomPostcomp M ((bimoduleHomModuleFunctor p).map g)) 0 (e.symm x) := by
    apply e'.injective
    rw [e'.apply_symm_apply, nativeModuleZeroCohomologyEquivHomotopy_postcomp, e.apply_symm_apply]
  change nativeModuleZeroCohomologyLinearEquivHomotopy ((bimoduleTensorModuleFunctor p).obj M) N'
    (homologyMap (bimoduleHomComplexIso p M N').hom 0
      (e'.symm (x ≫ (toModuleHomotopy A).map ((bimoduleHomModuleFunctor p).map g)))) = _
  rw [ha]
  have h := congrArg (fun k : moduleHomComplex M ((bimoduleHomModuleFunctor p).obj N) ⟶
      moduleHomComplex ((bimoduleTensorModuleFunctor p).obj M) N' => homologyMap k 0 (e.symm x))
    (bimoduleHomComplexIso_postcomp p M g)
  simp only [homologyMap_comp, ModuleCat.comp_apply] at h
  rw [h, nativeModuleZeroCohomologyEquivHomotopy_postcomp]
  rfl

end DGAlgebra

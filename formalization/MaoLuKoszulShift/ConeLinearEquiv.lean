import MaoLuKoszulShift.ConeCoordinates
import MaoLuDGSupport.ModuleConeFromCochainDecomposition
import MaoLuDGSupport.ModuleHomCone

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def signedSwapLinearEquiv (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] (s : ℤˣ) : (X × Y) ≃ₗ[R] (Y × X) where
  toFun z := (z.2,s • z.1)
  invFun z := (s⁻¹ • z.2,z.1)
  left_inv z := by simp [smul_smul]
  right_inv z := by simp [smul_smul]
  map_add' z w := by simp [smul_add]
  map_smul' r z := by
    apply Prod.ext
    · rfl
    · exact smul_comm s r z.1

def coneComponentLinearEquiv {K L : Complex.{u,u} R} (f : K ⟶ L)
    (p q : ℤ) (h : p+1=q) : (CochainComplex.mappingCone f).X p ≃ₗ[R] K.X q × L.X p := by
  subst q
  exact complexConeComponentLinearEquiv f p

theorem coneComponentLinearEquiv_fst {K L : Complex.{u,u} R} (f : K ⟶ L)
    (p q : ℤ) (h : p+1=q) (x : (CochainComplex.mappingCone f).X p) :
    (coneComponentLinearEquiv f p q h x).1 =
      (CochainComplex.mappingCone.fst f).val.v p q h x := by
  subst q
  rfl

theorem coneComponentLinearEquiv_snd {K L : Complex.{u,u} R} (f : K ⟶ L)
    (p q : ℤ) (h : p+1=q) (x : (CochainComplex.mappingCone f).X p) :
    (coneComponentLinearEquiv f p q h x).2 =
      (CochainComplex.mappingCone.snd f).v p p (add_zero p) x := by
  subst q
  rfl

variable {A B : DGAlgebra.Algebra R}

def homConeComponentLinearEquiv (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') (q : ℤ) :
    aLinearCochains (moduleCone f) (leftUnderlying M) q ≃ₗ[R]
      (shiftModule (moduleCone (homOpPrecomp M f)) (-1)).X.X q :=
  ((moduleConeFromCochainLinearEquiv f (leftUnderlying M) (q+ -1) q (by omega)).trans
    (signedSwapLinearEquiv _ _ (q+1).negOnePow)).trans
      (coneComponentLinearEquiv (homOpPrecomp M f).hom (q+ -1) q (by omega)).symm

theorem homConeMap_component_equiv (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N')
    (q : ℤ) (z : aLinearCochains (moduleCone f) (leftUnderlying M) q) :
    (homConeMap M f).hom.f q z = homConeComponentLinearEquiv M f q z := by
  apply (coneComponentLinearEquiv (homOpPrecomp M f).hom (q+ -1) q (by omega)).injective
  change _ = (coneComponentLinearEquiv (homOpPrecomp M f).hom (q+ -1) q (by omega))
    ((coneComponentLinearEquiv (homOpPrecomp M f).hom (q+ -1) q (by omega)).symm _)
  rw [LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · rw [coneComponentLinearEquiv_fst]
    exact homConeMap_fst M f q z
  · rw [coneComponentLinearEquiv_snd]
    exact homConeMap_snd M f q z

end
end MaoLuKoszulShift

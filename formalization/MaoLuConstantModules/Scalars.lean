import MaoLuTwistFaithful
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

namespace MaoLuConstantModules
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def scalarElement (s : S) : (constantAlgebra (R := R) S).X.X 0 :=
  ⟨s,by intro h; exact (h rfl).elim⟩

def scalarLinear (M : LeftModule (constantAlgebra (R := R) S)) (q : ℤ) (s : S) :
    M.X.X q →ₗ[R] M.X.X q := homogeneousAction M 0 q q (zero_add q) (scalarElement s)

theorem scalarLinear_apply (M : LeftModule (constantAlgebra (R := R) S)) (q : ℤ) (s : S)
    (m : M.X.X q) :
    scalarLinear M q s m=actionComponent M 0 q q (zero_add q) (scalarElement s ⊗ₜ[R] m) := rfl

theorem constantRegular_component (i j q : ℤ) (h : i+j=q) :
    actionComponent (regularModule (constantAlgebra (R := R) S)) i j q h=constantMul S i j q h :=
  (constantProduct S).ι_multiplication i j q h

theorem scalarLinear_one (M : LeftModule (constantAlgebra (R := R) S)) (q : ℤ) (m : M.X.X q) :
    scalarLinear M q 1 m=m := by
  have h := congrArg (fun z => z m) (actionComponent_unit (constantAlgebra S) M q)
  change (actionComponent M 0 q q (zero_add q))
    ((algebraUnitComponent (constantAlgebra S) ▷ M.X.X q) ((λ_ (M.X.X q)).inv m)) = m at h
  have he : algebraUnitComponent (constantAlgebra (R := R) S)=constantUnit0 S :=
    constantUnit_component S
  rw [he] at h
  simp only [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] at h
  change actionComponent M 0 q q (zero_add q)
    (scalarElement (algebraMap R S 1) ⊗ₜ[R] m)=m at h
  rw [map_one] at h
  exact h

theorem scalarLinear_eq_leftElem (M : LeftModule (constantAlgebra (R := R) S))
    (q : ℤ) (s : S) (m : M.X.X q) :
    scalarLinear M q s m=MaoLuBimod.leftElem
      (InternalModule.toBimodObj (constantAlgebra S) M) 0 q q (zero_add q) (scalarElement s) m := rfl

theorem scalarLinear_mul (M : LeftModule (constantAlgebra (R := R) S))
    (q : ℤ) (s t : S) (m : M.X.X q) :
    scalarLinear M q (s*t) m=scalarLinear M q s (scalarLinear M q t m) := by
  let BM := InternalModule.toBimodObj (constantAlgebra S) M
  have hm : MaoLuBimod.mulElem (constantAlgebra (R := R) S) 0 0 0 rfl
      (scalarElement s) (scalarElement t)=scalarElement (s*t) := by
    change actionComponent (regularModule (constantAlgebra S)) 0 0 0 rfl
      (scalarElement s ⊗ₜ[R] scalarElement t)=_
    rw [constantRegular_component]
    rfl
  have h := MaoLuBimod.leftElem_assoc' BM 0 0 q 0 q q rfl (zero_add q) (by omega)
    (scalarElement s) (scalarElement t) m
  rw [hm] at h
  simpa only [scalarLinear_eq_leftElem] using h

def componentModule (M : LeftModule (constantAlgebra (R := R) S)) (q : ℤ) : Module S (M.X.X q) where
  smul s m := scalarLinear M q s m
  one_smul := scalarLinear_one M q
  mul_smul := scalarLinear_mul M q
  smul_add s x y := map_add (scalarLinear M q s) x y
  smul_zero s := map_zero (scalarLinear M q s)
  add_smul s t m := by
    change homogeneousAction M 0 q q (zero_add q) (scalarElement (s+t)) m = _
    have he : scalarElement (R := R) (s+t)=scalarElement s+scalarElement t := rfl
    rw [he,map_add,LinearMap.add_apply]
    rfl
  zero_smul m := by
    change homogeneousAction M 0 q q (zero_add q) (scalarElement (0 : S)) m=0
    change homogeneousAction M 0 q q (zero_add q) 0 m=0
    rw [map_zero,LinearMap.zero_apply]

theorem component_smul (M : LeftModule (constantAlgebra (R := R) S)) (q : ℤ) (s : S) (m : M.X.X q) :
    letI := componentModule M q
    s • m=scalarLinear M q s m := rfl

theorem leftElementAction_component (M : LeftModule (constantAlgebra (R := R) S))
    (q : ℤ) (s : S) (m : M.X.X q) :
    ((leftElementAction _ _ (constantElement (R := R) s)).app
      (InternalModule.toBimodObj (constantAlgebra S) M)).f q m = scalarLinear M q s m := by
  change (((λ_ M.X).inv.f q ≫ (constantElement s ▷ M.X).f q ≫ (actionMap M).f q) m)=_
  have hi : (λ_ M.X).inv.f q=(λ_ (M.X.X q)).inv ≫
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ▷ M.X.X q) ≫
        ιTensorObj (𝟙_ (Complex R)) M.X 0 q q (zero_add q) :=
    HomologicalComplex.leftUnitor'_inv M.X q
  rw [hi]
  simp only [Category.assoc]
  rw [tensorRight_component_map_assoc,←comp_whiskerRight_assoc,constantElement_component]
  simp only [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply]
  have he : constantElement0 (R := R) s 1=scalarElement s := by
    apply Subtype.ext
    change (1 : R) • s=s
    exact one_smul R s
  exact congrArg (fun a => actionComponent M 0 q q (zero_add q) (a ⊗ₜ[R] m)) he

theorem differential_smul (M : LeftModule (constantAlgebra (R := R) S))
    (p q : ℤ) (s : S) (m : M.X.X p) :
    M.X.d p q (scalarLinear M p s m)=scalarLinear M q s (M.X.d p q m) := by
  let a := (leftElementAction _ _ (constantElement (R := R) s)).app
    (InternalModule.toBimodObj (constantAlgebra S) M)
  have h := congrArg (fun z => z m) (a.comm p q)
  change M.X.d p q (a.f p m)=a.f q (M.X.d p q m) at h
  rw [leftElementAction_component,leftElementAction_component] at h
  exact h

end
end MaoLuConstantModules

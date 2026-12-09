import MaoLuExt.HomBasis
import DGAlgebra.ModuleCohomology

namespace MaoLuExt
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R] {B : DGAlgebra.Algebra R}

def endIdentity (M : LeftModule B) : aLinearCochains M M 0 :=
  ⟨Cochain.ofHom (𝟙 M.X),isALinear_strictMap (𝟙 M)⟩

@[simp] theorem endIdentity_d (M : LeftModule B) :
    moduleHomDifferential M M 0 1 (endIdentity M)=0 := by
  apply Subtype.ext
  exact δ_ofHom (𝟙 M.X)

def endUnit0 (M : LeftModule B) : ModuleCat.of R R ⟶ (moduleHomComplex M M).X 0 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (endIdentity M))

def endUnit (M : LeftModule B) : 𝟙_ (DGAlgebra.Complex R) ⟶ moduleHomComplex M M :=
  mkHomFromSingle (endUnit0 M) (by
    intro q hq
    change (0 : ℤ)+1=q at hq
    subst q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change moduleHomDifferential M M 0 1 (r • endIdentity M)=0
    rw [map_smul,endIdentity_d,smul_zero])

@[simp] theorem endUnit_component (M : LeftModule B) :
    (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ≫ (endUnit M).f 0=endUnit0 M := by
  rw [endUnit,mkHomFromSingle_f,Iso.inv_hom_id_assoc]

/-- Product order is ordinary function composition: the left factor acts last. -/
def endCompLinear (M : LeftModule B) (i j q : ℤ) (h : i+j=q) :
    aLinearCochains M M i →ₗ[R] aLinearCochains M M j →ₗ[R] aLinearCochains M M q where
  toFun f :=
    {toFun := fun g => moduleCochainComp g f (by omega)
     map_add' g u := Subtype.ext (Cochain.add_comp g.val u.val f.val (by omega))
     map_smul' r g := Subtype.ext (Cochain.smul_comp r g.val f.val (by omega))}
  map_add' f g := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact Cochain.comp_add u.val f.val g.val (by omega)
  map_smul' r f := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact Cochain.comp_smul u.val r f.val (by omega)

def endComp (M : LeftModule B) (i j q : ℤ) (h : i+j=q) :
    (moduleHomComplex M M).X i ⊗ (moduleHomComplex M M).X j ⟶ (moduleHomComplex M M).X q :=
  ModuleCat.ofHom (TensorProduct.lift (endCompLinear M i j q h))

@[simp] theorem endComp_apply (M : LeftModule B) (i j q : ℤ) (h : i+j=q)
    (f : aLinearCochains M M i) (g : aLinearCochains M M j) :
    endComp M i j q h (f ⊗ₜ[R] g)=moduleCochainComp g f (by omega) :=
  TensorProduct.lift.tmul f g

def endProduct (M : LeftModule B) : GradedProduct (moduleHomComplex M M) where
  unit := endUnit M
  component := endComp M
  comm_d i j q h := by
    subst q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro f g
    simpa [ModuleCat.comp_apply,endComp_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,ModuleCat.MonoidalCategory.whiskerLeft_apply]
      using moduleCochainComp_δ g f (show j+i=i+j by omega)
  left_unit j := by
    rw [endUnit_component]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    simp [endComp_apply,endUnit0,endIdentity,ModuleCat.comp_apply]
    change moduleCochainComp f ((1 : R) • endIdentity M) (by omega)=f
    rw [one_smul]
    apply Subtype.ext
    simp [moduleCochainComp,endIdentity]
  right_unit i := by
    rw [endUnit_component]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    simp [endComp_apply,endUnit0,endIdentity,ModuleCat.comp_apply]
    change moduleCochainComp ((1 : R) • endIdentity M) f (by omega)=f
    rw [one_smul]
    apply Subtype.ext
    simp [moduleCochainComp,endIdentity]
  assoc i j k q h := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro fg u
    refine TensorProduct.induction_on fg ?_ ?_ ?_
    · simp
    · intro f g
      exact (moduleCochainComp_assoc u g f (by omega) (by omega) (by omega)).symm
    · intro x y hx hy
      simp only [map_add,TensorProduct.add_tmul,hx,hy]

/-- The actual signed A-linear endomorphism DG algebra, as an internal algebra object. -/
def endDG (M : LeftModule B) : DGAlgebra.Algebra R := (endProduct M).toAlgebra

abbrev endDG1 (R : Type) [CommRing R] := endDG (vectorModule (MaoLuResolution.semiFree1 R))
abbrev endDG2 (R : Type) [CommRing R] := endDG (vectorModule (MaoLuResolution.semiFree2 R))

end
end MaoLuExt

import MaoLuMinimalization.ImageComplex

namespace MaoLuMinimalization
open CategoryTheory Module MaoLuLocalTilting
noncomputable section
variable {S ι M : Type} [CommRing S] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module S M]
variable (b : Basis ι S M) (g : M→ₗ[S]S) (i : ι) (hi : g (b i)=1)

def kernelBasisVector (j : {j : ι // j≠i}) : LinearMap.ker g :=
  ⟨b j.val-g (b j.val) • b i,by simp only [LinearMap.mem_ker,map_sub,map_smul,hi,smul_eq_mul,mul_one,sub_self]⟩

def kernelCoordinates : LinearMap.ker g →ₗ[S] ({j : ι // j≠i}→S) where
  toFun x j := basisCoordinate b j.val x.val
  map_add' x y := funext (fun j => (basisCoordinate b j.val).map_add x.val y.val)
  map_smul' s x := funext (fun j => (basisCoordinate b j.val).map_smul s x.val)

def kernelFromCoordinates : ({j : ι // j≠i}→S) →ₗ[S] LinearMap.ker g where
  toFun v := ∑ j, v j • kernelBasisVector b g i hi j
  map_add' v w := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' s v := by simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

theorem basis_expansion_except (x : M) :
    x=basisCoordinate b i x • b i+∑ j : {j : ι // j≠i}, basisCoordinate b j.val x • b j.val := by
  exact (b.sum_equivFun x).symm.trans (Fintype.sum_eq_add_sum_subtype_ne _ i)

include hi in
theorem coordinate_ext_except {x y : M} (hg : g x=g y)
    (h : ∀ j : ι, j≠i → basisCoordinate b j x=basisCoordinate b j y) : x=y := by
  have hx := basis_expansion_except b i x
  have hy := basis_expansion_except b i y
  have hs : (∑ j : {j : ι // j≠i}, basisCoordinate b j.val x • b j.val)=
      ∑ j : {j : ι // j≠i}, basisCoordinate b j.val y • b j.val := by
    apply Finset.sum_congr rfl
    intro j _
    rw [h j.val j.property]
  have hc : basisCoordinate b i x=basisCoordinate b i y := by
    have he := congrArg g (hx.trans (congrArg (fun z => basisCoordinate b i x • b i+z) hs))
    have he' := congrArg g hy
    simp only [map_add,map_smul,hi,smul_eq_mul,mul_one] at he he'
    exact add_right_cancel (he.symm.trans (hg.trans he'))
  exact hx.trans ((congrArg₂ (fun a z => a • b i+z) hc hs).trans hy.symm)

theorem kernelCoordinates_fromCoordinates (v : {j : ι // j≠i}→S) :
    kernelCoordinates b g i (kernelFromCoordinates b g i hi v)=v := by
  funext l
  change basisCoordinate b l.val (kernelFromCoordinates b g i hi v).val=v l
  simp only [kernelFromCoordinates,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Submodule.coe_smul,
    kernelBasisVector]
  change basisCoordinate b l.val (∑ j : {j : ι // j≠i}, v j •
    (b j.val-g (b j.val) • b i))=v l
  simp only [map_sum,map_smul,map_sub,basisCoordinate_basis,smul_eq_mul]
  have hil : i≠l.val := Ne.symm l.property
  simp only [if_neg hil,mul_zero,sub_zero]
  have hd (j : {j : ι // j≠i}) : (j.val=l.val) ↔ j=l := Subtype.ext_iff.symm
  simp only [hd,mul_ite,mul_one,mul_zero]
  simp

theorem kernelFromCoordinates_coordinates (x : LinearMap.ker g) :
    kernelFromCoordinates b g i hi (kernelCoordinates b g i x)=x := by
  apply Subtype.ext
  apply coordinate_ext_except b g i hi
  · exact (kernelFromCoordinates b g i hi (kernelCoordinates b g i x)).property.trans x.property.symm
  · intro j hj
    exact congrFun (kernelCoordinates_fromCoordinates b g i hi (kernelCoordinates b g i x)) ⟨j,hj⟩

def kernelCoordinateEquiv : LinearMap.ker g ≃ₗ[S] ({j : ι // j≠i}→S) where
  __ := kernelCoordinates b g i
  invFun := kernelFromCoordinates b g i hi
  left_inv := kernelFromCoordinates_coordinates b g i hi
  right_inv := kernelCoordinates_fromCoordinates b g i hi

def splitFunctionalKernelBasis : Basis {j : ι // j≠i} S (LinearMap.ker g) :=
  Basis.ofEquivFun (kernelCoordinateEquiv b g i hi)

end
end MaoLuMinimalization

import DGAlgebra.HomComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace MaoLuDerivedTensor
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k]

def fieldCycles (K : Complex.{u,u} k) (q : ℤ) : Submodule k (K.X q) :=
  LinearMap.ker (K.d q (q+1)).hom

def differentialToCycles (K : Complex.{u,u} k) (p q : ℤ) : K.X p →ₗ[k] fieldCycles K q where
  toFun x := ⟨K.d p q x,by
    exact congrArg (fun f : K.X p ⟶ K.X (q+1) => f x) (K.d_comp_d p q (q+1))⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := Subtype.ext ((K.d p q).hom.map_smul r x)

theorem differentialToCycles_surjective (K : Complex.{u,u} k) (hK : K.Acyclic)
    (p q : ℤ) (h : p+1=q) : Function.Surjective (differentialToCycles K p q) := by
  intro z
  have he := (K.exactAt_iff' p q (q+1)
    (ComplexShape.prev_eq' _ (by exact h))
    (ComplexShape.next_eq' _ (by rfl))).mp (hK q)
  obtain ⟨x,hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp he z.val z.property
  exact ⟨x,Subtype.ext hx⟩

def fieldCycleSection (K : Complex.{u,u} k) (hK : K.Acyclic) (p q : ℤ) (h : p+1=q) :
    fieldCycles K q →ₗ[k] K.X p :=
  Classical.choose ((differentialToCycles K p q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (differentialToCycles_surjective K hK p q h)))

theorem fieldCycleSection_spec (K : Complex.{u,u} k) (hK : K.Acyclic) (p q : ℤ) (h : p+1=q) :
    (differentialToCycles K p q).comp (fieldCycleSection K hK p q h)=LinearMap.id :=
  Classical.choose_spec ((differentialToCycles K p q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (differentialToCycles_surjective K hK p q h)))

theorem fieldCycleSection_d (K : Complex.{u,u} k) (hK : K.Acyclic) (p q : ℤ) (h : p+1=q)
    (z : fieldCycles K q) : K.d p q (fieldCycleSection K hK p q h z)=z.val :=
  congrArg Subtype.val (LinearMap.congr_fun (fieldCycleSection_spec K hK p q h) z)

def fieldCycleProjection (K : Complex.{u,u} k) (hK : K.Acyclic) (q : ℤ) : K.X q →ₗ[k] fieldCycles K q :=
  LinearMap.codRestrict (fieldCycles K q)
    (LinearMap.id-(fieldCycleSection K hK q (q+1) rfl).comp (differentialToCycles K q (q+1))) (by
      intro x
      change K.d q (q+1) (x-fieldCycleSection K hK q (q+1) rfl (differentialToCycles K q (q+1) x))=0
      rw [map_sub,fieldCycleSection_d]
      exact sub_self _)

theorem fieldCycleProjection_val (K : Complex.{u,u} k) (hK : K.Acyclic) (q : ℤ) (x : K.X q) :
    (fieldCycleProjection K hK q x).val=
      x-fieldCycleSection K hK q (q+1) rfl (differentialToCycles K q (q+1) x) := rfl

theorem fieldCycleProjection_closed (K : Complex.{u,u} k) (hK : K.Acyclic) (q : ℤ)
    (x : K.X q) (hx : K.d q (q+1) x=0) :
    fieldCycleProjection K hK q x=⟨x,hx⟩ := by
  apply Subtype.ext
  rw [fieldCycleProjection_val]
  have hd : differentialToCycles K q (q+1) x=0 := Subtype.ext hx
  rw [hd,map_zero,sub_zero]

theorem fieldCycleProjection_d (K : Complex.{u,u} k) (hK : K.Acyclic) (q : ℤ) (x : K.X q) :
    fieldCycleProjection K hK (q+1) (K.d q (q+1) x)=differentialToCycles K q (q+1) x := by
  have hd : K.d (q+1) (q+1+1) (K.d q (q+1) x)=0 :=
    congrArg (fun f : K.X q ⟶ K.X (q+1+1) => f x) (K.d_comp_d q (q+1) (q+1+1))
  rw [fieldCycleProjection_closed K hK (q+1) _ hd]
  rfl

end
end MaoLuDerivedTensor

import MaoLuDual.AlgebraElements
import MaoLuDual.HomRightAction

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def regularVectorComplex (E : DGAlgebra.Algebra R) (n : ℕ) : DGAlgebra.Complex.{u,u} R where
  X q := ModuleCat.of R (Fin n → E.X.X q)
  d p q := ModuleCat.ofHom {
    toFun v j := E.X.d p q (v j)
    map_add' v w := by funext j; exact map_add _ _ _
    map_smul' r v := by funext j; exact (E.X.d p q).hom.map_smul r (v j) }
  shape p q h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext j
    exact congrArg (fun f : E.X.X p ⟶ E.X.X q => f (v j)) (E.X.shape p q h)
  d_comp_d' p q r _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext j
    exact congrArg (fun f : E.X.X p ⟶ E.X.X r => f (v j)) (E.X.d_comp_d p q r)

def regularVectorAction (E : DGAlgebra.Algebra R) (n : ℕ) (i j q : ℤ) (h : i+j=q) :
    E.X.X i ⊗ (regularVectorComplex E n).X j ⟶ (regularVectorComplex E n).X q :=
  ModuleCat.ofHom (TensorProduct.lift {
    toFun a := {
      toFun v t := mulElem E i j q h a (v t)
      map_add' v w := by funext t; exact mulElem_add_right E i j q h a (v t) (w t)
      map_smul' r v := by
        funext t
        exact (congrArg ((multiplication E).f q) (tmul_smul_right E.X E.X i j q h r a (v t))).trans
          (((multiplication E).f q).hom.map_smul r _) }
    map_add' a b := by ext v t; exact mulElem_add_left E i j q h a b (v t)
    map_smul' r a := by
      ext v t
      exact (congrArg ((multiplication E).f q) (tmul_smul_left E.X E.X i j q h r a (v t))).trans
        (((multiplication E).f q).hom.map_smul r _) })

@[simp] theorem regularVectorAction_apply (E : DGAlgebra.Algebra R) (n : ℕ)
    (i j q : ℤ) (h : i+j=q) (a : E.X.X i) (v : Fin n → E.X.X j) (t : Fin n) :
    regularVectorAction E n i j q h (a ⊗ₜ[R] v) t=mulElem E i j q h a (v t) := by
  rfl

def regularVectorGradedAction (E : DGAlgebra.Algebra R) (n : ℕ) :
    GradedAction E (regularVectorComplex E n) where
  component := regularVectorAction E n
  comm_d i j q h := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a v
    funext t
    exact mulElem_d E i j (i+j) q rfl h a (v t)
  unit_smul j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext t
    have he := congrArg (fun f : E.X.X j ⟶ E.X.X j => f (v t))
      (actionComponent_unit E (regularModule E) j)
    simpa only [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,regularAction_mulElem] using he
  mul_smul i j k q h := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro ab v
    refine TensorProduct.induction_on ab ?_ ?_ ?_
    · simp only [map_zero,TensorProduct.zero_tmul]
    · intro a b
      funext t
      exact mulElem_assoc E i j k (i+j) (j+k) q rfl rfl h a b (v t)
    · intro x y hx hy
      simp only [TensorProduct.add_tmul,map_add,hx,hy]

def regularVectorModule (E : DGAlgebra.Algebra R) (n : ℕ) : LeftModule E :=
  (regularVectorGradedAction E n).toModule

end
end MaoLuDual

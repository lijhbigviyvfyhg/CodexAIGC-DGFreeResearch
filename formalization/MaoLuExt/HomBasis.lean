import MaoLuExt.Modules
import DGAlgebra.ModuleCochainComponents

namespace MaoLuExt
open MaoLuDG MaoLuResolution CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

def basisVector (j : Fin n) : zVectorPiece R n 0 := ⟨Pi.single j 1,zVector_basis j⟩

def coefficient (p : ℤ) (j : Fin n) : zVectorPiece R n p →ₗ[R] zAlgPiece R p where
  toFun v := ⟨v.val j,v.property j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gradedCell (p : ℤ) (j : Fin n) : zAlgPiece R p →ₗ[R] zVectorPiece R n p where
  toFun a := ⟨cell j a.val,by
    intro k
    by_cases h : k=j
    · subst k
      change ZDegree (R:=R) p ((Pi.single j a.val : F R n) j)
      have he : (Pi.single j a.val : F R n) j=a.val := by simp
      rw [he]
      exact a.property
    · simpa [cell,Pi.single_apply,h,Ne.symm h] using zDegree_zero (R:=R) p⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem gradedCell_sum (p : ℤ) (v : zVectorPiece R n p) :
    (∑ j : Fin n,gradedCell p j (coefficient p j v))=v := by
  apply Subtype.ext
  simpa only [Submodule.coe_sum,gradedCell,coefficient] using cell_sum v.val

@[simp] theorem vector_homogeneousAction_val (S : FiniteSemiFree D n)
    (i j q : ℤ) (h : i+j=q) (a : zAlgPiece R i) (v : zVectorPiece R n j) :
    (homogeneousAction (vectorModule S) i j q h a v).val=a.val • v.val := by
  unfold homogeneousAction
  rw [vector_actionComponent]
  change ((TensorProduct.lift (vectorActionLinear (R:=R) (n:=n) i j q h)) (a ⊗ₜ[R] v)).val=_
  have he : TensorProduct.lift (vectorActionLinear (R:=R) (n:=n) i j q h) (a ⊗ₜ[R] v)=
      vectorActionLinear i j q h a v := TensorProduct.lift.tmul a v
  exact congrArg Subtype.val he

theorem vector_action_basis (S : FiniteSemiFree D n) (p : ℤ) (j : Fin n) (a : zAlgPiece R p) :
    homogeneousAction (vectorModule S) p 0 p (add_zero p) a (basisVector j)=gradedCell p j a := by
  apply Subtype.ext
  rw [vector_homogeneousAction_val]
  change a.val • Pi.single j (1 : A R)=cell j a.val
  funext k
  by_cases h : k=j
  · subst k; simp [cell,Pi.smul_apply]
  · simp [cell,Pi.single_apply,h,Ne.symm h,Pi.smul_apply]

theorem action_unit (N : LeftModule (dgAlgebra D)) (p : ℤ) (w : N.X.X p) :
    homogeneousAction N 0 p p (zero_add p) (⟨1,(zDegree_nat 0 _).mpr (by simpa using inDegree_scalar (R:=R) (L:=Fin 3) 1)⟩ : zAlgPiece R 0) w=w := by
  have h := congrArg (fun f : N.X.X p ⟶ N.X.X p => f w)
    (actionComponent_unit (dgAlgebra D) N p)
  change _=w at h
  simpa [algebraUnitComponent,algebraUnit_component,homogeneousAction,TensorProduct.curry_apply,
    ModuleCat.comp_apply,ModuleCat.MonoidalCategory.whiskerRight_apply,algebraUnit0] using h

theorem action_assoc (N : LeftModule (dgAlgebra D)) (i j p : ℤ)
    (a : zAlgPiece R i) (b : zAlgPiece R j) (w : N.X.X p) :
    homogeneousAction N (i+j) p (i+j+p) rfl
      ⟨a.val*b.val,zDegree_mul a.property b.property⟩ w =
    homogeneousAction N i (j+p) (i+j+p) (by omega) a
      (homogeneousAction N j p (j+p) rfl b w) := by
  have h := congrArg (fun f : (zAlgPiece R i ⊗[R] zAlgPiece R j) ⊗[R] N.X.X p →ₗ[R] N.X.X (i+j+p) =>
    f ((a ⊗ₜ[R] b) ⊗ₜ[R] w)) (congrArg (fun f => f.hom) (actionComponent_assoc (dgAlgebra D) N i j p (i+j+p) rfl))
  simpa [algebra_actionComponent,homogeneousAction,TensorProduct.curry_apply,
    ModuleCat.hom_comp,ModuleCat.comp_apply,ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,algebraMul,algebraMulLinear] using h

def fromBasisLinear (N : LeftModule (dgAlgebra D)) (q p r : ℤ) (h : p+q=r)
    (w : Fin n → N.X.X q) : zVectorPiece R n p →ₗ[R] N.X.X r :=
  ∑ j : Fin n, (q*p).negOnePow •
    ((homogeneousAction N p q r (by omega)).flip (w j)).comp (coefficient p j)

def fromBasisCochain (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    (q : ℤ) (w : Fin n → N.X.X q) : Cochain (vectorModule S).X N.X q :=
  Cochain.mk fun p r h => ModuleCat.ofHom (fromBasisLinear N q p r h w)

@[simp] theorem fromBasis_v (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    (q p r : ℤ) (h : p+q=r) (w : Fin n → N.X.X q) (v : zVectorPiece R n p) :
    (fromBasisCochain S N q w).v p r h v=
      ∑ j : Fin n,(q*p).negOnePow • homogeneousAction N p q r (by omega) (coefficient p j v) (w j) := by
  simp [fromBasisCochain,fromBasisLinear,LinearMap.sum_apply]
  rfl

theorem fromBasis_aLinear (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    (q : ℤ) (w : Fin n → N.X.X q) : IsALinear (fromBasisCochain S N q w) := by
  apply (isALinear_iff_components _).mpr
  intro i p r h
  subst r
  rw [vector_actionComponent]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a v
  change (fromBasisCochain S N q w).v (i+p) (i+p+q) rfl
      ⟨a.val • v.val,zVector_smul a.property v.property⟩ =
    (q*i).negOnePow • homogeneousAction N i (p+q) (i+p+q) (by omega) a
      ((fromBasisCochain S N q w).v p (p+q) rfl v)
  rw [fromBasis_v,fromBasis_v,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (q*(i+p)).negOnePow • homogeneousAction N (i+p) q (i+p+q) rfl
      ⟨a.val*v.val j,zDegree_mul a.property (v.property j)⟩ (w j)=_
  have hA := action_assoc N i p q a (coefficient p j v) (w j)
  change homogeneousAction N (i+p) q (i+p+q) rfl
    ⟨a.val*v.val j,zDegree_mul a.property (v.property j)⟩ (w j)=_ at hA
  rw [hA,mul_add,Int.negOnePow_add,mul_smul]
  simp only [Units.smul_def,map_zsmul] <;> rfl

def fromBasis (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    (q : ℤ) (w : Fin n → N.X.X q) : aLinearCochains (vectorModule S) N q :=
  ⟨fromBasisCochain S N q w,fromBasis_aLinear S N q w⟩

def evaluateBasis (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D)) (q : ℤ) :
    aLinearCochains (vectorModule S) N q →ₗ[R] (Fin n → N.X.X q) where
  toFun f j := f.val.v 0 q (zero_add q) (basisVector j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_fromBasis (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    (q : ℤ) (w : Fin n → N.X.X q) : evaluateBasis S N q (fromBasis S N q w)=w := by
  funext j
  change (fromBasisCochain S N q w).v 0 q (zero_add q) (basisVector j)=w j
  rw [fromBasis_v]
  simp only [mul_zero,Int.negOnePow_zero,one_smul]
  rw [Finset.sum_eq_single j]
  · have hc : coefficient 0 j (basisVector j)=(⟨1,(zDegree_nat 0 _).mpr (by simpa using inDegree_scalar (R:=R) (L:=Fin 3) 1)⟩ : zAlgPiece R 0) := by
      apply Subtype.ext
      simp [coefficient,basisVector]
    rw [hc]
    exact action_unit N q (w j)
  · intro k _ hkj
    have hc : coefficient (R:=R) 0 k (basisVector (R:=R) j)=0 := by
      apply Subtype.ext
      simp [coefficient,basisVector,Pi.single_apply,hkj,Ne.symm hkj]
    rw [hc,map_zero,LinearMap.zero_apply]
  · simp

theorem cochain_cell (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    {q : ℤ} (f : aLinearCochains (vectorModule S) N q) (p : ℤ) (j : Fin n) (a : zAlgPiece R p) :
    f.val.v p (p+q) rfl (gradedCell p j a)=
      (q*p).negOnePow • homogeneousAction N p q (p+q) rfl a (evaluateBasis S N q f j) := by
  have hc := Cochain.congr_v (f.property p (p+q) rfl a) 0 (p+q) (by omega)
  rw [Cochain.comp_v _ _ rfl 0 p (p+q) (by omega) rfl,
    Cochain.units_smul_v,
    Cochain.comp_v _ _ (by omega) 0 q (p+q) (by omega) (by omega)] at hc
  have he := congrArg (fun g => g (basisVector j)) hc
  simp only [actionCochain,Cochain.mk_v,add_zero,zero_add] at he
  change f.val.v p (p+q) rfl (homogeneousAction (vectorModule S) p 0 p (add_zero p) a (basisVector j))=
    (q*p).negOnePow • homogeneousAction N p q (p+q) rfl a
      (f.val.v 0 q (zero_add q) (basisVector j)) at he
  rw [vector_action_basis] at he
  exact he

theorem from_evaluateBasis (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    (q : ℤ) (f : aLinearCochains (vectorModule S) N q) :
    fromBasis S N q (evaluateBasis S N q f)=f := by
  apply Subtype.ext
  apply Cochain.ext
  intro p r h
  subst r
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (fromBasisCochain S N q (evaluateBasis S N q f)).v p (p+q) rfl v=f.val.v p (p+q) rfl v
  rw [fromBasis_v]
  conv_rhs => rw [← gradedCell_sum p v,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (cochain_cell S N f p j _).symm

/-- The full signed A-linear Hom graded module, in every integer degree. -/
def homBasisEquiv (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D)) (q : ℤ) :
    aLinearCochains (vectorModule S) N q ≃ₗ[R] (Fin n → N.X.X q) :=
  LinearEquiv.ofBijective (evaluateBasis S N q)
    ⟨fun f g h => by rw [← from_evaluateBasis S N q f,← from_evaluateBasis S N q g,h],
      fun w => ⟨fromBasis S N q w,evaluate_fromBasis S N q w⟩⟩

end
end MaoLuExt

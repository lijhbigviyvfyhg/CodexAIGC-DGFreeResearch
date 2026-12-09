import MaoLuResolution.Grading

namespace MaoLuResolution
open MaoLuDG
noncomputable section
variable {R : Type} [CommRing R] {n : ℕ}

/-- Actual A-linear maps to R with the A-action induced by augmentation. -/
def augHom (R : Type) [CommRing R] (n : ℕ) : Submodule R (F R n →ₗ[R] R) where
  carrier := {f | ∀ a v, f (a • v)=augmentation R a*f v}
  zero_mem' := by simp
  add_mem' hf hg a v := by simp only [LinearMap.add_apply,hf a v,hg a v,mul_add]
  smul_mem' r f hf a v := by
    simp only [LinearMap.smul_apply,hf a v,smul_eq_mul]
    ring

def homEvaluate : augHom R n →ₗ[R] (Fin n → R) where
  toFun f i := f.val (Pi.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def homFromCoefficients (r : Fin n → R) : augHom R n :=
  ⟨{toFun := fun v => ∑ i : Fin n, augmentation R (v i)*r i
    map_add' v w := by simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    map_smul' a v := by
      simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]},by
    intro a v
    change (∑ j : Fin n, augmentation R ((a • v) j)*r j)=augmentation R a*(∑ j : Fin n, augmentation R (v j)*r j)
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]⟩

theorem homEvaluate_from (r : Fin n → R) : homEvaluate (homFromCoefficients r)=r := by
  funext i
  simp [homEvaluate,homFromCoefficients,Pi.single_apply]

theorem homFrom_evaluate (f : augHom R n) : homFromCoefficients (homEvaluate f)=f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have hcell (i : Fin n) (a : A R) : f.val (cell i a)=augmentation R a*f.val (Pi.single i 1) := by
    have hc : cell i a=a • Pi.single i (1 : A R) := by
      funext j
      by_cases h : i=j <;> simp [cell,Pi.single_apply,h,Pi.smul_apply,smul_eq_mul]
    rw [hc]
    exact f.property a _
  have hsum:=congrArg f.val (cell_sum v)
  simp only [map_sum,hcell] at hsum
  exact hsum

def homToTrivialEquiv : augHom R n ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.ofBijective homEvaluate
    ⟨fun f g h => by rw [← homFrom_evaluate f,← homFrom_evaluate g,h],
      fun r => ⟨homFromCoefficients r,homEvaluate_from r⟩⟩

theorem hom_value (f : augHom R n) (v : F R n) :
    f.val v=∑ i : Fin n, augmentation R (v i)*homEvaluate f i := by
  exact (congrArg (fun f : augHom R n => f.val v) (homFrom_evaluate f)).symm

theorem homToTrivial_df1 (f : augHom R 3) (v : F R 3) : f.val (df1 R v)=0 := by
  rw [hom_value]
  apply Finset.sum_eq_zero
  intro i _
  have h : augmentation R ((df1 R v) i)=0 := augF_df1 i v
  rw [h,zero_mul]

theorem homToTrivial_df2 (f : augHom R 4) (v : F R 4) : f.val (df2 R v)=0 := by
  rw [hom_value]
  apply Finset.sum_eq_zero
  intro i _
  have h : augmentation R ((df2 R v) i)=0 := augF_df2 i v
  rw [h,zero_mul]

/-- Degree of an actual augmented A-linear map to the trivial module in degree zero. -/
def HomDegree (j : ℤ) (f : augHom R n) : Prop :=
  ∀ (q : ℕ) (v : F R n), VectorDegree q v → (q : ℤ)+j≠0 → f.val v=0

theorem hom_degree_zero (f : augHom R n) : HomDegree 0 f := by
  intro q v hv hq
  have hq' : q≠0 := by omega
  rw [hom_value]
  apply Finset.sum_eq_zero
  intro i _
  have ha : augmentation R (v i)=0 := by
    rw [augmentation_eq_coeff]
    exact wordCoeff_inDegree_eq_zero (hv i) [] (by simpa using hq'.symm)
  rw [ha,zero_mul]

theorem hom_degree_ne_zero {j : ℤ} (hj : j≠0) (f : augHom R n) (hf : HomDegree j f) : f=0 := by
  apply homToTrivialEquiv.injective
  change homEvaluate f=homEvaluate 0
  funext i
  exact hf 0 (Pi.single i 1) (basis_degree i) (by simpa using hj)

end
end MaoLuResolution

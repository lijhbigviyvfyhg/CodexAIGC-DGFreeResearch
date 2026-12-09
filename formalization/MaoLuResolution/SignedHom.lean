import MaoLuResolution.HomToTrivial

namespace MaoLuResolution
open MaoLuDG CategoryTheory
noncomputable section
variable {R : Type} [CommRing R] {n : ℕ}

/-- The Koszul sign on a degree-p input for a degree-j map, valid also for negative j. -/
def homSign (R : Type) [CommRing R] (j : ℤ) (p : ℕ) : R := (-1) ^ (j*(p : ℤ)).natAbs

def SignedAugLinear (j : ℤ) (f : F R n →ₗ[R] R) : Prop :=
  ∀ p (a : A R), InDegree p a → ∀ v, f (a • v)=homSign R j p*(augmentation R a*f v)

theorem augmentation_positive {p : ℕ} {a : A R} (ha : InDegree p a) (hp : p≠0) :
    augmentation R a=0 := by
  rw [augmentation_eq_coeff]
  exact wordCoeff_inDegree_eq_zero ha [] (by simpa using hp.symm)

theorem augHom_signed (j : ℤ) (f : augHom R n) : SignedAugLinear j f.val := by
  intro p a ha v
  rw [f.property]
  by_cases hp : p=0
  · subst p; simp [homSign]
  · rw [augmentation_positive ha hp,zero_mul,mul_zero]

theorem signed_augHom (j : ℤ) (f : F R n →ₗ[R] R) (hf : SignedAugLinear j f) : f ∈ augHom R n := by
  intro a v
  let h : A R →ₗ[R] R :=
    {toFun := fun a => f (a • v)
     map_add' a b := by rw [add_smul,map_add]
     map_smul' r a := by rw [smul_assoc,map_smul,RingHom.id_apply]}
  let k : A R →ₗ[R] R :=
    {toFun := fun a => augmentation R a*f v
     map_add' a b := by rw [map_add,add_mul]
     map_smul' r a := by simp only [map_smul,RingHom.id_apply,smul_eq_mul,mul_assoc]}
  have heq : h=k := by
    apply linear_word_ext
    intro w
    change f (word R w • v)=augmentation R (word R w)*f v
    have hw:=hf w.length (word R w) (inDegree_word w) v
    cases w with
    | nil => simpa [homSign] using hw
    | cons a w =>
      have hz : augmentation R (word R (a::w))=0 := augmentation_positive (inDegree_word _) (by simp)
      simpa only [hz,zero_mul,mul_zero] using hw
  exact DFunLike.congr_fun heq a

theorem signed_augHom_iff (j : ℤ) (f : F R n →ₗ[R] R) : SignedAugLinear j f ↔ f ∈ augHom R n :=
  ⟨signed_augHom j f,fun h => augHom_signed j ⟨f,h⟩⟩

/-- The actual degree-j maps to the degree-zero trivial DG module.
Signed A-linearity is equivalent to the augmentation condition by the theorem above. -/
def homPiece (R : Type) [CommRing R] (n : ℕ) (j : ℤ) : Submodule R (augHom R n) where
  carrier := HomDegree j
  zero_mem' := by intro _ _ _ _; rfl
  add_mem' hf hg q v hv hq := by simp [hf q v hv hq,hg q v hv hq]
  smul_mem' r f hf q v hv hq := by simp [hf q v hv hq]

theorem homPiece_zero : homPiece R n 0=⊤ := by
  apply top_unique
  intro f _
  exact hom_degree_zero f

theorem homPiece_ne_zero {j : ℤ} (hj : j≠0) : homPiece R n j=⊥ := by
  apply le_antisymm
  · intro f hf
    exact hom_degree_ne_zero hj f hf
  · exact bot_le

def homZeroEquiv : homPiece R n 0 ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.ofBijective ((homToTrivialEquiv (R:=R) (n:=n)).toLinearMap.comp (homPiece R n 0).subtype)
    ⟨fun f g h => Subtype.ext (homToTrivialEquiv.injective h),
      fun r => ⟨⟨homFromCoefficients r,hom_degree_zero _⟩,homEvaluate_from r⟩⟩

/-- The genuine Hom differential, not an assumed zero differential. -/
def rawHomD1 (j : ℤ) (f : augHom R 3) : F R 3 →ₗ[R] R :=
  -(homSign R j 1) • f.val.comp (df1 R)
def rawHomD2 (j : ℤ) (f : augHom R 4) : F R 4 →ₗ[R] R :=
  -(homSign R j 1) • f.val.comp (df2 R)

theorem rawHomD1_zero (j : ℤ) (f : augHom R 3) : rawHomD1 j f=0 := by
  apply LinearMap.ext
  intro v
  simp [rawHomD1,homToTrivial_df1]
theorem rawHomD2_zero (j : ℤ) (f : augHom R 4) : rawHomD2 j f=0 := by
  apply LinearMap.ext
  intro v
  simp [rawHomD2,homToTrivial_df2]

def homD1 (j : ℤ) : homPiece R 3 j →ₗ[R] homPiece R 3 (j+1) where
  toFun f := ⟨⟨rawHomD1 j f.val,by rw [rawHomD1_zero]; exact (augHom R 3).zero_mem⟩,by
    change HomDegree (j+1) ⟨rawHomD1 j f.val,_⟩
    intro q v _ _
    simp [rawHomD1_zero]⟩
  map_add' f g := by apply Subtype.ext; apply Subtype.ext; simp [rawHomD1_zero]
  map_smul' r f := by apply Subtype.ext; apply Subtype.ext; simp [rawHomD1_zero]
def homD2 (j : ℤ) : homPiece R 4 j →ₗ[R] homPiece R 4 (j+1) where
  toFun f := ⟨⟨rawHomD2 j f.val,by rw [rawHomD2_zero]; exact (augHom R 4).zero_mem⟩,by
    change HomDegree (j+1) ⟨rawHomD2 j f.val,_⟩
    intro q v _ _
    simp [rawHomD2_zero]⟩
  map_add' f g := by apply Subtype.ext; apply Subtype.ext; simp [rawHomD2_zero]
  map_smul' r f := by apply Subtype.ext; apply Subtype.ext; simp [rawHomD2_zero]

theorem homD1_zero (j : ℤ) : homD1 (R:=R) j=0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  exact rawHomD1_zero j f.val
theorem homD2_zero (j : ℤ) : homD2 (R:=R) j=0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  exact rawHomD2_zero j f.val

end
end MaoLuResolution

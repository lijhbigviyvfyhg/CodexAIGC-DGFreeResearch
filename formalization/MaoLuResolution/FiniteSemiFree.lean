import MaoLuResolution.Basic

namespace MaoLuResolution
open MaoLuDG CategoryTheory
noncomputable section
variable {R : Type} [CommRing R]

/-- The first k basis vectors of the actual free left A-module. -/
def cellFiltration (R : Type) [CommRing R] (n k : ℕ) : Submodule (A R) (F R n) where
  carrier := {v | ∀ i : Fin n, k ≤ i.val → v i=0}
  zero_mem' _ _ := rfl
  add_mem' hv hw i hi := by simp [hv i hi,hw i hi]
  smul_mem' a _ hv i hi := by simp [Pi.smul_apply,hv i hi]

theorem cellFiltration_mono (n : ℕ) {k l : ℕ} (h : k≤l) :
    cellFiltration R n k ≤ cellFiltration R n l := fun _ hv i hi => hv i (h.trans hi)

theorem cellFiltration_zero (n : ℕ) : cellFiltration R n 0=⊥ := by
  apply le_antisymm
  · intro v hv
    change v=0
    funext i
    exact hv i (Nat.zero_le _)
  · exact bot_le

theorem cellFiltration_top (n : ℕ) : cellFiltration R n n=⊤ := by
  apply top_unique
  intro _ _ i hi
  exact (Nat.not_le_of_gt i.isLt hi).elim

theorem basis_degree {n : ℕ} (i : Fin n) : VectorDegree 0 (Pi.single i (1 : A R)) := by
  intro j
  by_cases h : j=i
  · subst j
    simpa using (inDegree_scalar (R:=R) (L:=Fin 3) 1)
  · simpa [Pi.single_apply,h,Ne.symm h] using (inDegree_zero (R:=R) (L:=Fin 3) 0)

theorem df1_lower (j : Fin 3) : df1 R (Pi.single j 1) ∈ cellFiltration R 3 j.val := by
  have hd : d1 R (1 : A R)=0 := by simpa using d1_scalar (R:=R) 1
  intro i hi
  fin_cases j <;> fin_cases i <;> simp_all [df1,Pi.single_apply]

theorem df2_lower (j : Fin 4) : df2 R (Pi.single j 1) ∈ cellFiltration R 4 j.val := by
  have hd : d2 R (1 : A R)=0 := by simpa using d2_scalar (R:=R) 1
  intro i hi
  fin_cases j <;> fin_cases i <;> simp_all [df2,Pi.single_apply]

/-- An actual finite free graded DG module, with a finite semi-basis in degree zero.
The underlying module and filtration are fixed, and all differential laws are fields.
Instances below prove these fields for the two paper differentials. -/
structure FiniteSemiFree (D : DGData R) (n : ℕ) where
  delta : F R n →ₗ[R] F R n
  square : ∀ v, delta (delta v)=0
  degree : ∀ {q v}, VectorDegree q v → VectorDegree (q+1) (delta v)
  leibniz : ∀ a v, delta (a • v)=D.d a • v+signMap R a • delta v
  lower : ∀ j : Fin n, delta (Pi.single j 1) ∈ cellFiltration R n j.val

def semiFree1 (R : Type) [CommRing R] : FiniteSemiFree (data1 R) 3 where
  delta := df1 R
  square := df1_square
  degree := df1_degree
  leibniz := df1_leibniz
  lower := df1_lower

def semiFree2 (R : Type) [CommRing R] : FiniteSemiFree (data2 R) 4 where
  delta := df2 R
  square := df2_square
  degree := df2_degree
  leibniz := df2_leibniz
  lower := df2_lower

namespace FiniteSemiFree
variable {D : DGData R} {n : ℕ} (S : FiniteSemiFree D n)

def componentD (q : ℕ) : vectorPiece R n q →ₗ[R] vectorPiece R n (q+1) where
  toFun x := ⟨S.delta x,S.degree x.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def complex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (vectorPiece R n q))
    (fun q => ModuleCat.ofHom (S.componentD q)) (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact S.square x.val)

@[simp] theorem componentD_val (q : ℕ) (x : vectorPiece R n q) :
    (S.componentD q x).val=S.delta x.val := rfl

theorem underlying_free : Module.Free (A R) (F R n) := inferInstance

end FiniteSemiFree

abbrev complex1 (R : Type) [CommRing R] := (semiFree1 R).complex
abbrev complex2 (R : Type) [CommRing R] := (semiFree2 R).complex

end
end MaoLuResolution

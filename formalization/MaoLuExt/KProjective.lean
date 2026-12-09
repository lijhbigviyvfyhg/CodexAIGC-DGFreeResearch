import MaoLuExt.Augmentation
import DGAlgebra.ModuleDerivedHom

namespace MaoLuExt
open MaoLuDG MaoLuResolution CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

theorem cochain_lower_zero (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    {q p : ℤ} (f : aLinearCochains (vectorModule S) N q) (k : ℕ)
    (hf : ∀ j : Fin n, j.val<k → evaluateBasis S N q f j=0)
    (v : zVectorPiece R n p) (hv : v.val ∈ cellFiltration R n k) (r : ℤ) (hpr : p+q=r) :
    f.val.v p r hpr v=0 := by
  rw [← from_evaluateBasis S N q f]
  change (fromBasisCochain S N q (evaluateBasis S N q f)).v p r hpr v=0
  rw [fromBasis_v]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val<k
  · rw [hf j hj,map_zero,smul_zero]
  · have hc : coefficient p j v=0 := Subtype.ext (hv j (by omega))
    rw [hc,map_zero,LinearMap.zero_apply,smul_zero]

theorem differential_evaluate (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    (q r : ℤ) (h : q+1=r) (f : aLinearCochains (vectorModule S) N q) (j : Fin n) :
    evaluateBasis S N r (moduleHomDifferential (vectorModule S) N q r f) j =
      N.X.d q r (evaluateBasis S N q f j)+
        r.negOnePow • f.val.v 1 r (by omega)
          ((vectorComplex S).d 0 1 (basisVector j)) := by
  change (δ q r f.val).v 0 r (zero_add r) (basisVector j)=_
  rw [δ_v q r h _ 0 r (zero_add r) q 1 (by omega) rfl]
  rfl

theorem closed_evaluate (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    {q : ℤ} (f : aLinearCochains (vectorModule S) N q)
    (hf : moduleHomDifferential (vectorModule S) N q (q+1) f=0)
    (j : Fin n) (hl : ∀ l : Fin n, l.val<j.val → evaluateBasis S N q f l=0) :
    N.X.d q (q+1) (evaluateBasis S N q f j)=0 := by
  have h := congrFun (congrArg (evaluateBasis S N (q+1)) hf) j
  rw [differential_evaluate S N q (q+1) rfl] at h
  have hd := cochain_lower_zero S N f j.val hl
    ((vectorComplex S).d 0 1 (basisVector j)) (S.lower j) (q+1) (by omega)
  simpa [hd] using h

theorem single_differential_evaluate (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    (q r : ℤ) (h : q+1=r) (j l : Fin n) (hl : l.val≤j.val) (u : N.X.X q) :
    evaluateBasis S N r
      (moduleHomDifferential (vectorModule S) N q r (fromBasis S N q (Pi.single j u))) l =
      if l=j then N.X.d q r u else 0 := by
  rw [differential_evaluate S N q r h,evaluate_fromBasis]
  have hd := cochain_lower_zero S N (fromBasis S N q (Pi.single j u)) l.val
    (by intro a ha; rw [evaluate_fromBasis]; simp [Pi.single_apply,show a≠j by intro he; subst a; omega,show j≠a by intro he; subst a; omega])
    ((vectorComplex S).d 0 1 (basisVector l)) (S.lower l) r (by omega)
  rw [hd,smul_zero,add_zero]
  by_cases he : l=j
  · subst l; simp
  · simp [Pi.single_apply,he,Ne.symm he]

/-- Every closed homogeneous map out of the actual finite semi-free module
has a homogeneous null homotopy when the target is acyclic. -/
theorem hom_cycle_boundary (S : FiniteSemiFree D n) (N : LeftModule (dgAlgebra D))
    (hN : ∀ q : ℤ, N.X.ExactAt q) (q : ℤ)
    (z : aLinearCochains (vectorModule S) N q)
    (hz : moduleHomDifferential (vectorModule S) N q (q+1) z=0) :
    ∃ h : aLinearCochains (vectorModule S) N (q-1),
      moduleHomDifferential (vectorModule S) N (q-1) q h=z := by
  let d := moduleHomDifferential (vectorModule S) N (q-1) q
  have H : ∀ k : ℕ, k≤n → ∃ h : aLinearCochains (vectorModule S) N (q-1),
      ∀ j : Fin n, j.val<k → evaluateBasis S N q (d h) j=evaluateBasis S N q z j := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0,by intro j hj; omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨h,hh⟩ := ih (by omega)
      let j : Fin n := ⟨k,by omega⟩
      let v := z-d h
      have hv : moduleHomDifferential (vectorModule S) N q (q+1) v=0 := by
        rw [map_sub,hz]
        have hd : moduleHomDifferential (vectorModule S) N q (q+1) (d h)=0 := by
          apply Subtype.ext
          exact δ_δ (q-1) q (q+1) h.val
        rw [hd,sub_self]
      have hvl : ∀ l : Fin n, l.val<j.val → evaluateBasis S N q v l=0 := by
        intro l hl
        change evaluateBasis S N q (z-d h) l=0
        rw [map_sub]
        exact sub_eq_zero.mpr (hh l hl).symm
      have hcl := closed_evaluate S N v hv j hvl
      have hex := (N.X.exactAt_iff' (q-1) q (q+1) (by simp) (by simp)).mp (hN q)
      obtain ⟨u,hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex (evaluateBasis S N q v j) hcl
      change N.X.d (q-1) q u=evaluateBasis S N q v j at hu
      let s := fromBasis S N (q-1) (Pi.single j u)
      refine ⟨h+s,?_⟩
      intro l hl
      change evaluateBasis S N q (d (h+s)) l=evaluateBasis S N q z l
      rw [map_add,map_add]
      change evaluateBasis S N q (d h) l+evaluateBasis S N q (d s) l=evaluateBasis S N q z l
      have hs := single_differential_evaluate S N (q-1) q (by omega) j l (by dsimp [j]; omega) u
      change evaluateBasis S N q (d s) l=_ at hs
      rw [hs]
      by_cases he : l=j
      · subst l
        rw [if_pos rfl,hu]
        change evaluateBasis S N q (d h) j+evaluateBasis S N q (z-d h) j=_
        rw [map_sub]
        simp
      · rw [if_neg he,add_zero]
        exact hh l (by have hne : l.val≠j.val := fun hh => he (Fin.ext hh); dsimp [j] at *; omega)
  obtain ⟨h,hh⟩ := H n le_rfl
  refine ⟨h,(homBasisEquiv S N q).injective ?_⟩
  funext j
  exact hh j j.isLt

theorem vectorModule_isKProjective (S : FiniteSemiFree D n) : IsKProjective (vectorModule S) := by
  intro N hN q
  rw [(moduleHomComplex (vectorModule S) N).exactAt_iff' (q-1) q (q+1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro z hz
  exact hom_cycle_boundary S N (fun q => (exactAt_iff_isZero_homology N.X q).mpr (hN q)) q z hz

def kProjectiveResolution1 (R : Type) [CommRing R] : KProjectiveResolution (trivialModule (data1 R)) where
  source := vectorModule (semiFree1 R)
  map := dgAugmentation1 R
  projective := vectorModule_isKProjective _
  quasiIso := dgAugmentation1_quasiIso R

def kProjectiveResolution2 (R : Type) [CommRing R] : KProjectiveResolution (trivialModule (data2 R)) where
  source := vectorModule (semiFree2 R)
  map := dgAugmentation2 R
  projective := vectorModule_isKProjective _
  quasiIso := dgAugmentation2_quasiIso R

theorem end_to_trivial_quasiIso1 (R : Type) [CommRing R] :
    QuasiIso (moduleHomPostcomp (vectorModule (semiFree1 R)) (dgAugmentation1 R)) :=
  moduleHomPostcomp_quasiIso _ (vectorModule_isKProjective _) _ (dgAugmentation1_quasiIso R)
theorem end_to_trivial_quasiIso2 (R : Type) [CommRing R] :
    QuasiIso (moduleHomPostcomp (vectorModule (semiFree2 R)) (dgAugmentation2 R)) :=
  moduleHomPostcomp_quasiIso _ (vectorModule_isKProjective _) _ (dgAugmentation2_quasiIso R)

end
end MaoLuExt

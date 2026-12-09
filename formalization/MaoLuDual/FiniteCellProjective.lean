import MaoLuDual.FiniteCellData
import DGAlgebra.ModuleDerivedHom

namespace MaoLuDual
open CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {E : DGAlgebra.Algebra R} {n : ℕ}

namespace FiniteCellData
variable (S : FiniteCellData E n)

theorem cochain_lower_zero (N : LeftModule E) {q p : ℤ}
    (f : aLinearCochains S.source N q) (k : ℕ)
    (hf : ∀ j : Fin n, j.val<k → S.evaluateBasis N q f j=0)
    (v : Fin n → E.X.X p) (hv : ∀ j : Fin n, k≤j.val → v j=0)
    (r : ℤ) (hpr : p+q=r) : f.val.v p r hpr v=0 := by
  rw [← S.from_evaluateBasis N q f,S.fromBasis_v]
  have he : (∑ j : Fin n, homogeneousAction N p q r hpr (v j) (S.evaluateBasis N q f j))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val<k
    · rw [hf j hj,map_zero]
    · rw [hv j (by omega),map_zero,LinearMap.zero_apply]
  rw [he,smul_zero]

theorem differential_evaluate (N : LeftModule E) (q r : ℤ) (h : q+1=r)
    (f : aLinearCochains S.source N q) (j : Fin n) :
    S.evaluateBasis N r (moduleHomDifferential S.source N q r f) j=
      N.X.d q r (S.evaluateBasis N q f j)+
        r.negOnePow • f.val.v 1 r (by omega) (S.source.X.d 0 1 (regularVectorBasis E n j)) := by
  change (δ q r f.val).v 0 r (zero_add r) (regularVectorBasis E n j)=_
  rw [δ_v q r h _ 0 r (zero_add r) q 1 (by omega) rfl]
  rfl

theorem closed_evaluate (N : LeftModule E) {q : ℤ}
    (f : aLinearCochains S.source N q)
    (hf : moduleHomDifferential S.source N q (q+1) f=0) (j : Fin n)
    (hl : ∀ l : Fin n, l.val<j.val → S.evaluateBasis N q f l=0) :
    N.X.d q (q+1) (S.evaluateBasis N q f j)=0 := by
  have he := congrFun (congrArg (S.evaluateBasis N (q+1)) hf) j
  rw [S.differential_evaluate N q (q+1) rfl] at he
  have hd := S.cochain_lower_zero N f j.val hl
    (S.source.X.d 0 1 (regularVectorBasis E n j)) (S.basis_d_lower j) (q+1) (by omega)
  simpa only [hd,smul_zero,add_zero,map_zero,Pi.zero_apply] using he

theorem single_differential_evaluate (N : LeftModule E) (q r : ℤ) (h : q+1=r)
    (j l : Fin n) (hl : l.val≤j.val) (u : N.X.X q) :
    S.evaluateBasis N r (moduleHomDifferential S.source N q r (S.fromBasis N q (Pi.single j u))) l=
      if l=j then N.X.d q r u else 0 := by
  rw [S.differential_evaluate N q r h,S.evaluate_fromBasis]
  have hd := S.cochain_lower_zero N (S.fromBasis N q (Pi.single j u)) l.val
    (by
      intro a ha
      rw [S.evaluate_fromBasis]
      simp [Pi.single_apply,show a≠j by intro he; subst a; omega,
        show j≠a by intro he; subst a; omega])
    (S.source.X.d 0 1 (regularVectorBasis E n l)) (S.basis_d_lower l) r (by omega)
  rw [hd,smul_zero,add_zero]
  by_cases he : l=j
  · subst l
    rw [if_pos rfl,Pi.single_eq_same]
  · rw [if_neg he,Pi.single_eq_of_ne he,map_zero]

/-- Every closed homogeneous map from a finite semibasis to an acyclic target is a boundary. -/
theorem hom_cycle_boundary (N : LeftModule E) (hN : ∀ q : ℤ, N.X.ExactAt q)
    (q : ℤ) (z : aLinearCochains S.source N q)
    (hz : moduleHomDifferential S.source N q (q+1) z=0) :
    ∃ h : aLinearCochains S.source N (q-1), moduleHomDifferential S.source N (q-1) q h=z := by
  let d := moduleHomDifferential S.source N (q-1) q
  have H : ∀ k : ℕ, k≤n → ∃ h : aLinearCochains S.source N (q-1),
      ∀ j : Fin n, j.val<k → S.evaluateBasis N q (d h) j=S.evaluateBasis N q z j := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0,by intro j hj; omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨h,hh⟩ := ih (by omega)
      let j : Fin n := ⟨k,by omega⟩
      let v := z-d h
      have hv : moduleHomDifferential S.source N q (q+1) v=0 := by
        rw [map_sub,hz]
        have hd : moduleHomDifferential S.source N q (q+1) (d h)=0 := by
          apply Subtype.ext
          exact δ_δ (q-1) q (q+1) h.val
        rw [hd,sub_self]
      have hvl : ∀ l : Fin n, l.val<j.val → S.evaluateBasis N q v l=0 := by
        intro l hl
        change S.evaluateBasis N q (z-d h) l=0
        rw [map_sub]
        exact sub_eq_zero.mpr (hh l hl).symm
      have hcl := S.closed_evaluate N v hv j hvl
      have hex := (N.X.exactAt_iff' (q-1) q (q+1) (by simp) (by simp)).mp (hN q)
      obtain ⟨u,hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex (S.evaluateBasis N q v j) hcl
      change N.X.d (q-1) q u=S.evaluateBasis N q v j at hu
      let s := S.fromBasis N (q-1) (Pi.single j u)
      refine ⟨h+s,?_⟩
      intro l hl
      change S.evaluateBasis N q (d (h+s)) l=S.evaluateBasis N q z l
      rw [map_add,map_add]
      change S.evaluateBasis N q (d h) l+S.evaluateBasis N q (d s) l=S.evaluateBasis N q z l
      have hs := S.single_differential_evaluate N (q-1) q (by omega) j l (by dsimp [j]; omega) u
      change S.evaluateBasis N q (d s) l=_ at hs
      rw [hs]
      by_cases he : l=j
      · subst l
        rw [if_pos rfl,hu]
        change S.evaluateBasis N q (d h) j+S.evaluateBasis N q (z-d h) j=_
        rw [map_sub]
        simp
      · rw [if_neg he,add_zero]
        exact hh l (by have hne : l.val≠j.val := fun hh => he (Fin.ext hh); dsimp [j] at *; omega)
  obtain ⟨h,hh⟩ := H n le_rfl
  refine ⟨h,(S.homBasisEquiv N q).injective ?_⟩
  funext j
  exact hh j j.isLt

theorem isKProjective_source : IsKProjective S.source := by
  intro N hN q
  rw [(moduleHomComplex S.source N).exactAt_iff' (q-1) q (q+1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro z hz
  exact S.hom_cycle_boundary N (fun q => (exactAt_iff_isZero_homology N.X q).mpr (hN q)) q z hz

end FiniteCellData

theorem diagonalCandidate1_isKProjective (R : Type) [CommRing R] : IsKProjective (diagonalCandidate1 R) :=
  (finiteCellData3 (operatorMaurerPair (diagonalCoefficients1 R))).isKProjective_source

theorem diagonalCandidate2_isKProjective (R : Type) [CommRing R] : IsKProjective (diagonalCandidate2 R) :=
  (finiteCellData4 (operatorMaurerTriple (diagonalCoefficients2 R))).isKProjective_source

end
end MaoLuDual

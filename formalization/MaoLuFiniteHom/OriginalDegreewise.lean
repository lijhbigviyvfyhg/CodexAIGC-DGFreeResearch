import MaoLuFiniteHom.DegreewiseCohomology
import Mathlib.Data.Fintype.Vector

namespace MaoLuFiniteHom
open CategoryTheory HomologicalComplex DGAlgebra MaoLuDG MaoLuExt
noncomputable section
variable {k : Type} [Field k]

theorem original_degreePiece_finite (n : ℕ) : Module.Finite k (degreePiece k (Fin 3) n) := by
  let W : List.Vector (Fin 3) n → PaperAlgebra k := fun w => word k w.val
  have heq : degreePiece k (Fin 3) n = Submodule.span k (Set.range W) := by
    apply le_antisymm
    · intro x hx
      exact inDegree_induction (P := fun x => x ∈ Submodule.span k (Set.range W))
        (Submodule.zero_mem _) (fun w hw => Submodule.subset_span ⟨⟨w,hw⟩,rfl⟩)
        (fun _ _ => Submodule.add_mem _) (fun r _ => Submodule.smul_mem _ r) hx
    · apply Submodule.span_le.2
      rintro _ ⟨w,rfl⟩
      exact w.property ▸ inDegree_word w.val
  apply Module.Finite.iff_fg.2
  rw [heq]
  exact Submodule.fg_span (Set.finite_range W)

theorem original_zAlgPiece_finite (n : ℤ) : Module.Finite k (zAlgPiece k n) := by
  by_cases hn : 0 ≤ n
  · have heq : zAlgPiece k n = degreePiece k (Fin 3) n.toNat := by
      ext x
      change ZDegree n x ↔ InDegree n.toNat x
      simp only [ZDegree, and_iff_left_iff_imp]
      intro _ hneg
      omega
    rw [heq]
    exact original_degreePiece_finite n.toNat
  · haveI : Subsingleton (zAlgPiece k n) := ⟨fun x y => by
      apply Subtype.ext
      exact (x.property.2 (by omega)).trans (y.property.2 (by omega)).symm⟩
    infer_instance

theorem complex_homology_finite (K : CochainComplex (ModuleCat k) ℤ) (n : ℤ)
    [Module.Finite k (K.X n)] : Module.Finite k (K.homology n) := by
  let S := K.sc n
  haveI : Module.Finite k S.X₂ := inferInstanceAs (Module.Finite k (K.X n))
  haveI : Module.Finite k S.moduleCatLeftHomologyData.H := by
    change Module.Finite k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  exact Module.Finite.equiv S.moduleCatHomologyIso.symm.toLinearEquiv

theorem original_regular_degreewiseCohomology (D : DGData k) :
    degreewiseCohomology (dgAlgebra D) ((toDerived (dgAlgebra D)).obj (regularModule (dgAlgebra D))) := by
  intro n
  letI : Module.Finite k ((dgAlgebra D).X.X n) := original_zAlgPiece_finite n
  letI : Module.Finite k ((moduleCohomology (dgAlgebra D) n).obj (regularModule (dgAlgebra D))) :=
    complex_homology_finite (dgAlgebra D).X n
  exact Module.Finite.equiv
    ((derivedCohomologyFactors (dgAlgebra D) n).app (regularModule (dgAlgebra D))).symm.toLinearEquiv

theorem original_compact_hom_finite (D : DGData k) (X Y : Derived (dgAlgebra D))
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hY : MaoLuCompact.IsCompact.{1,1,0} Y) :
    Module.Finite k (X ⟶ Y) :=
  compact_hom_finite (dgAlgebra D) (original_regular_degreewiseCohomology D) X Y hX hY

end
end MaoLuFiniteHom

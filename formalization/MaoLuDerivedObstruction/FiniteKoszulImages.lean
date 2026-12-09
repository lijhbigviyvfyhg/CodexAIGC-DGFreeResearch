import MaoLuDerivedObstruction.FiniteKoszulHom
import MaoLuDerivedObstruction.CompactNormalForm

namespace MaoLuDerivedObstruction
open CategoryTheory CategoryTheory.Limits DGAlgebra MaoLuDG MaoLuExt
open MaoLuKoszulFunctors MaoLuKoszulRestricted MaoLuKoszulGenerators MaoLuFiniteCohomology MaoLuFiniteHom
open MaoLuExactModels
noncomputable section
variable (k : Type) [Field k]

theorem finiteKoszul2_rigid (X : Derived (dgAlgebra (data2 k)))
    (hX : finiteCohomology (dgAlgebra (data2 k)) X)
    (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (n : ℤ) (hn : n ≠ 0) :
    Subsingleton ((koszulHomFunctor2 k).obj (Opposite.op X) ⟶
      ((koszulHomFunctor2 k).obj (Opposite.op X))⟦n⟧) := by
  let C := Derived (dgAlgebra (data2 k))
  let F := koszulHomFunctor2 k
  have hW : finiteCohomology (dgAlgebra (data2 k)) (X⟦-n⟧) :=
    (finiteCohomology (dgAlgebra (data2 k))).le_shift (-n) X hX
  let eS := (shiftFunctorCompIsoId C (-n) n (by omega)).app X
  let e : (X⟦-n⟧ ⟶ X) ≃ (X ⟶ X⟦n⟧) :=
    ((fullyFaithfulLinearHomEquiv (shiftFunctor C n) _ _).trans
      (Linear.homCongr k eS (Iso.refl _))).toEquiv
  have hS : Subsingleton (X⟦-n⟧ ⟶ X) := (equiv_subsingleton_iff e).2 (hrig n hn)
  have hT : Subsingleton (F.obj (Opposite.op X) ⟶ F.obj (Opposite.op (X⟦-n⟧))) :=
    (equiv_subsingleton_iff (finiteKoszulHomEquiv2 k (X⟦-n⟧) X hW hX)).1 hS
  let eT : F.obj (Opposite.op (X⟦-n⟧)) ≅ (F.obj (Opposite.op X))⟦n⟧ := by
    simpa only [neg_neg] using contravariantShiftIso F X (-n)
  exact (equiv_subsingleton_iff ((Iso.refl _).homCongr eT)).1 hT

theorem finiteKoszul2_commutativeEnd (X : Derived (dgAlgebra (data2 k)))
    (hX : finiteCohomology (dgAlgebra (data2 k)) X) (hcomm : CommutativeEnd X) :
    CommutativeEnd ((koszulHomFunctor2 k).obj (Opposite.op X)) := by
  intro f g
  obtain ⟨a,rfl⟩ := (finiteKoszulHomEquiv2 k X X hX hX).surjective f
  obtain ⟨b,rfl⟩ := (finiteKoszulHomEquiv2 k X X hX hX).surjective g
  simp only [finiteKoszulHomEquiv2_apply]
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hcomm a b]

theorem finiteKoszul2_not_isZero (X : Derived (dgAlgebra (data2 k)))
    (hX : finiteCohomology (dgAlgebra (data2 k)) X) (hne : ¬ IsZero X) :
    ¬ IsZero ((koszulHomFunctor2 k).obj (Opposite.op X)) := by
  intro hz
  have hT : Subsingleton ((koszulHomFunctor2 k).obj (Opposite.op X) ⟶
      (koszulHomFunctor2 k).obj (Opposite.op X)) := ⟨fun f g => hz.eq_of_src f g⟩
  have hS := (equiv_subsingleton_iff (finiteKoszulHomEquiv2 k X X hX hX)).2 hT
  exact hne ((IsZero.iff_id_eq_zero X).2 (hS.elim _ _))

theorem finiteKoszul2_normal_form (X : Derived (dgAlgebra (data2 k)))
    (hX : finiteCohomology (dgAlgebra (data2 k)) X) (hne : ¬ IsZero X)
    (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X) :
    ∃ n : ℤ, Nonempty ((koszulHomFunctor2 k).obj (Opposite.op X) ≅
      ((toDerived (MaoLuKoszulDual.constantAlgebra (R := k) (Truncated k 4))).obj
        (regularModule (MaoLuKoszulDual.constantAlgebra (Truncated k 4))))⟦n⟧) :=
  truncated4_compact_DG_normal_form k _
    (koszulOriginalCells_image_compact2 k X ((original_finiteCohomology_iff_retractCells X).1 hX))
    (finiteKoszul2_not_isZero k X hX hne)
    (fun n hn => finiteKoszul2_rigid k X hX hrig n (by omega))
    (finiteKoszul2_commutativeEnd k X hX hcomm)

end
end MaoLuDerivedObstruction

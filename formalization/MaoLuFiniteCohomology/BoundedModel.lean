import MaoLuFiniteCohomology.FiniteProperty
import MaoLuFiniteCohomology.TailQuotient

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits DGAlgebra HomologicalComplex MaoLuDG MaoLuExt
noncomputable section
variable {k : Type} [Field k] {D : DGData k}

theorem original_boundedAbove_model (M : LeftModule (dgAlgebra D)) (N : ℤ)
    (hM : ∀ q : ℤ, N < q → IsZero (M.X.homology q)) :
    ∃ Q : LeftModule (dgAlgebra D), ∃ π : M ⟶ Q,
      IsQuasiIso π ∧ ∀ q : ℤ, N < q → IsZero (Q.X.X q) := by
  obtain ⟨S, hS⟩ := (LinearMap.ker (M.X.d N (N + 1)).hom).exists_isCompl
  refine ⟨submoduleQuotient (originalTail M N S),
    submoduleQuotientProjection (originalTail M N S), ?_, originalTailQuotient_above M N S⟩
  apply submoduleQuotientProjection_quasiIso
  exact originalTail_exact M N S hS (fun q hq => (exactAt_iff_isZero_homology M.X q).2 (hM q hq))

theorem finiteCohomology_boundedAbove (A : DGAlgebra.Algebra k) {X : Derived A}
    (hX : finiteCohomology A X) :
    ∃ N : ℤ, ∀ q : ℤ, N < q → IsZero ((derivedCohomology A q).obj X) := by
  classical
  obtain ⟨N, hN⟩ := hX.2.bddAbove
  refine ⟨N, fun q hq => ?_⟩
  by_contra hz
  exact (not_le_of_gt hq) (hN hz)

theorem finiteCohomology_boundedBelow (A : DGAlgebra.Algebra k) {X : Derived A}
    (hX : finiteCohomology A X) :
    ∃ N : ℤ, ∀ q : ℤ, q < N → IsZero ((derivedCohomology A q).obj X) := by
  classical
  obtain ⟨N, hN⟩ := hX.2.bddBelow
  refine ⟨N, fun q hq => ?_⟩
  by_contra hz
  exact (not_le_of_gt hq) (hN hz)

theorem original_finiteCohomology_bounded_model (X : Derived (dgAlgebra D))
    (hX : finiteCohomology (dgAlgebra D) X) :
    ∃ Q : LeftModule (dgAlgebra D), ∃ N : ℤ,
      (∀ q : ℤ, N < q → IsZero (Q.X.X q)) ∧
        Nonempty ((toDerived (dgAlgebra D)).obj Q ≅ X) := by
  let L := toDerived (dgAlgebra D)
  letI : L.EssSurj := Localization.essSurj L (quasiIsomorphisms (dgAlgebra D))
  let M := L.objPreimage X
  let e := L.objObjPreimageIso X
  obtain ⟨N, hN⟩ := finiteCohomology_boundedAbove _ hX
  have hM (q : ℤ) (hq : N < q) : IsZero (M.X.homology q) := by
    let h := (derivedCohomologyFactors (dgAlgebra D) q).app M
    exact (hN q hq).of_iso (h.symm ≪≫ (derivedCohomology (dgAlgebra D) q).mapIso e)
  obtain ⟨Q, π, hπ, hQ⟩ := original_boundedAbove_model M N hM
  letI : IsIso (L.map π) := (toDerived_map_isIso_iff _ _).2 hπ
  exact ⟨Q, N, hQ, ⟨(asIso (L.map π)).symm ≪≫ e⟩⟩

end
end MaoLuFiniteCohomology


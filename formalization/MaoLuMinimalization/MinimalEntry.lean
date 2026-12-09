import MaoLuMinimalization.Pivot

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S]
variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
  (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (I : Ideal S)

theorem minimal_iff_basis_entries : IsMinimalOverIdeal K rank b I ↔
    ∀ (i j : ℤ) (ip : Fin (rank i)) (iq : Fin (rank j)),
      basisCoordinate (b j) iq (K.d i j (b i ip))∈I := by
  constructor
  · intro h i j ip iq
    exact h i j (b i ip) iq
  · intro h i j x iq
    have he := (b i).sum_equivFun x
    rw [←he]
    change ((basisCoordinate (b j) iq).comp (K.d i j).hom) (∑ ip, (b i).equivFun x ip • b i ip)∈I
    simp only [map_sum,map_smul]
    exact I.sum_mem (fun ip _ => I.smul_mem _ (h i j ip iq))

theorem exists_nonminimal_entry (hmin : ¬IsMinimalOverIdeal K rank b I) :
    ∃ (p : ℤ) (ip : Fin (rank p)) (iq : Fin (rank (p+1))),
      basisCoordinate (b (p+1)) iq (K.d p (p+1) (b p ip))∉I := by
  classical
  have hn := (minimal_iff_basis_entries K rank b I).not.mp hmin
  push_neg at hn
  obtain ⟨i,j,ip,iq,hij⟩ := hn
  have hrel : (ComplexShape.up ℤ).Rel i j := by
    by_contra he
    apply hij
    rw [K.shape i j he]
    change basisCoordinate (b j) iq 0∈I
    simpa only [map_zero] using I.zero_mem
  change i+1=j at hrel
  subst j
  exact ⟨i,ip,iq,hij⟩

theorem exists_unit_pivot (hunit : ∀ a : S, a∉I → IsUnit a)
    (hmin : ¬IsMinimalOverIdeal K rank b I) :
    ∃ (p : ℤ) (ip : Fin (rank p)) (iq : Fin (rank (p+1))) (u : Sˣ),
      basisCoordinate (b (p+1)) iq (K.d p (p+1) (b p ip))=(u:S) := by
  obtain ⟨p,ip,iq,ha⟩ := exists_nonminimal_entry K rank b I hmin
  obtain ⟨u,hu⟩ := hunit _ ha
  exact ⟨p,ip,iq,u,hu.symm⟩

end
end MaoLuMinimalization

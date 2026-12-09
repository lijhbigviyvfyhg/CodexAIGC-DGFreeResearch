import MaoLuShiftTwists

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open CochainComplex.HomComplex.Cochain
noncomputable section
variable {S : Type} [CommRing S]

theorem extremeLowerCochain_eq_zero (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (f : Cochain K K (p-q-1)) : f = 0 := by
  apply Cochain.ext
  intro i j hij
  by_cases hi : q < i
  · exact (hhi i hi).eq_of_src _ _
  · exact (hlo j (by omega)).eq_of_tgt _ _

theorem extremeHomotopyCochain_eq_zero (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    {f : K ⟶ K⟦p-q⟧} (h : Homotopy f 0) : Cochain.ofHomotopy h = 0 := by
  let e := Cochain.rightShiftAddEquiv (K := K) (L := K) (p-q-1) (p-q) (-1) (by omega)
  have hz : e.symm (Cochain.ofHomotopy h) = 0 := extremeLowerCochain_eq_zero K p q hlo hhi _
  exact e.symm.injective (hz.trans (e.symm.map_zero).symm)

theorem extremeHomotopy_implies_zero (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (f : K ⟶ K⟦p-q⟧) (h : Homotopy f 0) : f = 0 := by
  apply Cochain.ofHom_injective
  have hh := δ_ofHomotopy h
  have hz := extremeHomotopyCochain_eq_zero K p q hlo hhi h
  simpa only [hz,δ_zero,Cochain.ofHom_zero,sub_zero] using hh.symm

end
end MaoLuLocalTilting

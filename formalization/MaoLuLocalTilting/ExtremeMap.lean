import MaoLuLocalTilting.SupportedCochain

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex CochainComplex.HomComplex.Cochain
noncomputable section
variable {S : Type} [CommRing S]

theorem topToBottomMap_component (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (f : K.X q ⟶ K.X p) (hout : ∀ k : ℤ, f ≫ K.d p k = 0) (hin : ∀ i : ℤ, K.d i q ≫ f = 0) :
    (topToBottomMap K p q f hout hin).f q ≫ (K.shiftFunctorObjXIso (p-q) q p (by omega)).hom = f := by
  change ((topToBottomCochain K p q f).rightShift (p-q) 0 (zero_add _)).v q q (add_zero q) ≫
    (K.shiftFunctorObjXIso (p-q) q p (by omega)).hom = f
  rw [Cochain.rightShift_v _ (p-q) 0 (zero_add _) q q (add_zero q) p (by omega),
    topToBottomCochain_top,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem topToBottomMap_ne_zero (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (f : K.X q ⟶ K.X p) (hout : ∀ k : ℤ, f ≫ K.d p k = 0) (hin : ∀ i : ℤ, K.d i q ≫ f = 0)
    (hne : f ≠ 0) : topToBottomMap K p q f hout hin ≠ 0 := by
  intro h
  apply hne
  have he := congrArg (fun g : K ⟶ K⟦p-q⟧ => g.f q ≫
    (K.shiftFunctorObjXIso (p-q) q p (by omega)).hom) h
  exact (topToBottomMap_component K p q f hout hin).symm.trans (he.trans (by simp))

theorem topToBottomMap_not_nullhomotopic (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (f : K.X q ⟶ K.X p) (hout : ∀ k : ℤ, f ≫ K.d p k = 0) (hin : ∀ i : ℤ, K.d i q ≫ f = 0)
    (hne : f ≠ 0) : ¬Nonempty (Homotopy (topToBottomMap K p q f hout hin) 0) := by
  rintro ⟨h⟩
  exact topToBottomMap_ne_zero K p q f hout hin hne
    (extremeHomotopy_implies_zero K p q hlo hhi _ h)

theorem topToBottomMap_homotopyClass_ne_zero (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (f : K.X q ⟶ K.X p) (hout : ∀ k : ℤ, f ≫ K.d p k = 0) (hin : ∀ i : ℤ, K.d i q ≫ f = 0)
    (hne : f ≠ 0) :
    (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map (topToBottomMap K p q f hout hin) ≠ 0 := by
  intro hz
  let Q := HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)
  have he : Q.map (topToBottomMap K p q f hout hin) = Q.map (0 : K ⟶ K⟦p-q⟧) := by
    simpa only [Functor.map_zero] using hz
  exact topToBottomMap_not_nullhomotopic K p q hlo hhi f hout hin hne
    ⟨HomotopyCategory.homotopyOfEq _ _ he⟩

end
end MaoLuLocalTilting

import MaoLuLocalTilting.ExtremeCochain

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex CochainComplex.HomComplex.Cochain
noncomputable section
variable {S : Type} [CommRing S]

def topToBottomCochain (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (f : K.X q ⟶ K.X p) : Cochain K K (p-q) :=
  Cochain.mk (fun i j hij => if hi : i=q then
    eqToHom (congrArg K.X hi) ≫ f ≫ eqToHom (congrArg K.X (show p=j by omega)) else 0)

@[simp] theorem topToBottomCochain_top (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (f : K.X q ⟶ K.X p) : (topToBottomCochain K p q f).v q p (by omega) = f := by
  simp [topToBottomCochain]

theorem topToBottomCochain_off (K : CochainComplex (ModuleCat S) ℤ) (p q i j : ℤ)
    (hij : i+(p-q)=j) (f : K.X q ⟶ K.X p) (hi : i≠q) :
    (topToBottomCochain K p q f).v i j hij = 0 := by
  simp only [topToBottomCochain,Cochain.mk_v,dif_neg hi]

theorem topToBottomCochain_comp_d (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (f : K.X q ⟶ K.X p) (hf : ∀ k : ℤ, f ≫ K.d p k = 0)
    (i j k : ℤ) (hij : i+(p-q)=j) : (topToBottomCochain K p q f).v i j hij ≫ K.d j k = 0 := by
  by_cases hi : i=q
  · cases hi
    have hj : j=p := by omega
    cases hj
    rw [topToBottomCochain_top]
    exact hf k
  · rw [topToBottomCochain_off K p q i j hij f hi,zero_comp]

theorem topToBottomCochain_d_comp (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (f : K.X q ⟶ K.X p) (hf : ∀ i : ℤ, K.d i q ≫ f = 0)
    (i j k : ℤ) (hjk : j+(p-q)=k) : K.d i j ≫ (topToBottomCochain K p q f).v j k hjk = 0 := by
  by_cases hj : j=q
  · cases hj
    have hk : k=p := by omega
    cases hk
    rw [topToBottomCochain_top]
    exact hf i
  · rw [topToBottomCochain_off K p q j k hjk f hj,comp_zero]

theorem topToBottomCochain_closed (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (f : K.X q ⟶ K.X p) (hf : ∀ k : ℤ, f ≫ K.d p k = 0) (hg : ∀ i : ℤ, K.d i q ≫ f = 0) :
    δ (p-q) (p-q+1) (topToBottomCochain K p q f) = 0 := by
  apply Cochain.ext
  intro i j hij
  rw [δ_v (p-q) (p-q+1) rfl _ i j hij (i+(p-q)) (i+1) (by omega) rfl,Cochain.zero_v]
  simp only [Linear.units_smul_comp,topToBottomCochain_comp_d K p q f hf,
    topToBottomCochain_d_comp K p q f hg,smul_zero,zero_add]

def topToBottomCocycle (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (f : K.X q ⟶ K.X p) (hf : ∀ k : ℤ, f ≫ K.d p k = 0) (hg : ∀ i : ℤ, K.d i q ≫ f = 0) :
    Cocycle K K (p-q) := Cocycle.mk (topToBottomCochain K p q f) (p-q+1) rfl (topToBottomCochain_closed K p q f hf hg)

def topToBottomMap (K : CochainComplex (ModuleCat S) ℤ) (p q : ℤ)
    (f : K.X q ⟶ K.X p) (hf : ∀ k : ℤ, f ≫ K.d p k = 0) (hg : ∀ i : ℤ, K.d i q ≫ f = 0) :
    K ⟶ K⟦p-q⟧ := ((topToBottomCocycle K p q f hf hg).rightShift (p-q) 0 (zero_add _)).homOf

end
end MaoLuLocalTilting

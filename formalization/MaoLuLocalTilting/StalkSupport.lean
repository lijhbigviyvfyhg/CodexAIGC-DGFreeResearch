import MaoLuLocalTilting.ExtremeMap

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex CochainComplex.HomComplex.Cochain
noncomputable section
variable {S : Type} [CommRing S]

def SupportedAt (K : CochainComplex (ModuleCat S) ℤ) (p : ℤ) : Prop :=
  ∀ i : ℤ, i≠p → IsZero (K.X i)

theorem supportedAt_of_bounds (K : CochainComplex (ModuleCat S) ℤ) (p : ℤ)
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, p < i → IsZero (K.X i)) :
    SupportedAt K p := by
  intro i hi
  by_cases h : i<p
  · exact hlo i h
  · exact hhi i (by omega)

theorem supportedAt_d_eq_zero (K : CochainComplex (ModuleCat S) ℤ) (p : ℤ)
    (hs : SupportedAt K p) (i j : ℤ) : K.d i j=0 := by
  by_cases hi : i=p
  · by_cases hj : j=p
    · subst i; subst j
      exact K.shape p p (by change ¬p+1=p; omega)
    · exact (hs j hj).eq_of_tgt _ _
  · exact (hs i hi).eq_of_src _ _

theorem supportedAt_negativeCochain_eq_zero (K : CochainComplex (ModuleCat S) ℤ) (p : ℤ)
    (hs : SupportedAt K p) (n : ℤ) (hn : n<0) (f : Cochain K K n) : f=0 := by
  apply Cochain.ext
  intro i j hij
  by_cases hi : i=p
  · exact (hs j (by omega)).eq_of_tgt _ _
  · exact (hs i hi).eq_of_src _ _

theorem supportedAt_homotopic_eq (K : CochainComplex (ModuleCat S) ℤ) (p : ℤ)
    (hs : SupportedAt K p) (f g : K⟶K) (h : Homotopy f g) : f=g := by
  apply Cochain.ofHom_injective
  have hz := supportedAt_negativeCochain_eq_zero K p hs (-1) (by omega) (Cochain.ofHomotopy h)
  have hh := δ_ofHomotopy h
  rw [hz,δ_zero] at hh
  exact sub_eq_zero.mp hh.symm

theorem supportedAt_quotient_map_injective (K : CochainComplex (ModuleCat S) ℤ) (p : ℤ)
    (hs : SupportedAt K p) : Function.Injective
      (fun f : K⟶K => (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map f) := by
  intro f g hfg
  exact supportedAt_homotopic_eq K p hs f g (HomotopyCategory.homotopyOfEq f g hfg)

def stalkEnd (K : CochainComplex (ModuleCat S) ℤ) (p : ℤ) (hs : SupportedAt K p)
    (f : K.X p⟶K.X p) : K⟶K where
  f i := if hi : i=p then eqToHom (congrArg K.X hi) ≫ f ≫ eqToHom (congrArg K.X hi.symm) else 0
  comm' i j _ := by simp only [supportedAt_d_eq_zero K p hs,comp_zero,zero_comp]

@[simp] theorem stalkEnd_component (K : CochainComplex (ModuleCat S) ℤ) (p : ℤ)
    (hs : SupportedAt K p) (f : K.X p⟶K.X p) : (stalkEnd K p hs f).f p=f := by
  simp [stalkEnd]

def supportedAtSingleIso (K : CochainComplex (ModuleCat S) ℤ) (p : ℤ)
    (hs : SupportedAt K p) : K ≅ (single (ModuleCat S) (ComplexShape.up ℤ) p).obj (K.X p) where
  hom := mkHomToSingle (𝟙 _) (fun i _ => by simp [supportedAt_d_eq_zero K p hs])
  inv := mkHomFromSingle (𝟙 _) (fun i _ => by simp [supportedAt_d_eq_zero K p hs])
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i=p
    · subst i
      simp [mkHomToSingle_f,mkHomFromSingle_f]
    · exact (hs i hi).eq_of_src _ _
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i=p
    · subst i
      simp [mkHomToSingle_f,mkHomFromSingle_f]
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) p (K.X p) i hi).eq_of_src _ _

end
end MaoLuLocalTilting

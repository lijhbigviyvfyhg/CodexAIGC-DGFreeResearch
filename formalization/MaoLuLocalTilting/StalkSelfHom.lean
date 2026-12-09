import MaoLuLocalTilting.Amplitude
import MaoLuLocalTilting.StalkRank

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex CochainComplex.HomComplex.Cochain
noncomputable section
variable {S : Type} [CommRing S]

theorem supportedAt_homToNegativeShift_eq_zero (K : CochainComplex (ModuleCat S) ℤ)
    (p : ℤ) (hs : SupportedAt K p) (n : ℤ) (hn : n < 0) (f : K ⟶ K⟦n⟧) : f=0 := by
  let e := Cochain.rightShiftAddEquiv (K := K) (L := K) n n 0 (zero_add n)
  have hz : e.symm (Cochain.ofHom f)=0 := supportedAt_negativeCochain_eq_zero K p hs n hn _
  have hf : Cochain.ofHom f=0 := e.symm.injective (hz.trans (e.symm.map_zero).symm)
  exact Cochain.ofHom_injective (hf.trans (Cochain.ofHom_zero K (K⟦n⟧)).symm)

theorem supportedAt_hasNoNegativeSelfHom (K : CochainComplex (ModuleCat S) ℤ)
    (p : ℤ) (hs : SupportedAt K p) : HasNoNegativeSelfHom K := by
  intro n hn
  let Q := HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)
  constructor
  intro f g
  obtain ⟨f,rfl⟩ := Q.map_surjective f
  obtain ⟨g,rfl⟩ := Q.map_surjective g
  rw [supportedAt_homToNegativeShift_eq_zero K p hs n hn f,
    supportedAt_homToNegativeShift_eq_zero K p hs n hn g]

theorem regularEnd_comp_commute (f g : ModuleCat.of S S ⟶ ModuleCat.of S S) : f ≫ g=g ≫ f := by
  have hf (x : S) : f x=x*f 1 := by simpa using f.hom.map_smul x (1:S)
  have hg (x : S) : g x=x*g 1 := by simpa using g.hom.map_smul x (1:S)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change g (f x)=f (g x)
  rw [hg (f x),hf x,hf (g x),hg x]
  ac_rfl

theorem supportedAt_commutativeEnd (K : CochainComplex (ModuleCat.{0} S) ℤ)
    (p : ℤ) (hs : SupportedAt K p) (e : K.X p ≅ ModuleCat.of S S) : HasCommutativeHomotopyEnd K := by
  let Q := HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)
  intro f g
  obtain ⟨f,rfl⟩ := Q.map_surjective f
  obtain ⟨g,rfl⟩ := Q.map_surjective g
  rw [←Functor.map_comp,←Functor.map_comp]
  congr 1
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i=p
  · subst i
    simp only [HomologicalComplex.comp_f]
    apply (cancel_epi e.inv).mp
    apply (cancel_mono e.hom).mp
    have he := regularEnd_comp_commute (e.inv ≫ f.f p ≫ e.hom) (e.inv ≫ g.f p ≫ e.hom)
    simpa only [Category.assoc,Iso.hom_inv_id_assoc] using he
  · exact (hs i hi).eq_of_src _ _

end
end MaoLuLocalTilting

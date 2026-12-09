import MaoLuMinimalization.DerivedNormalForm

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S]
local instance : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem supportedAt_hasNoNegativeDerivedSelfHom (K : CochainComplex (ModuleCat.{0} S) ℤ)
    (p : ℤ) (hs : SupportedAt K p) : HasNoNegativeDerivedSelfHom K := by
  intro n hn
  letI : K.IsStrictlyLE p := (K.isStrictlyLE_iff p).mpr (fun i hi => hs i (by omega))
  letI : K.IsStrictlyGE p := (K.isStrictlyGE_iff p).mpr (fun i hi => hs i (by omega))
  letI : (K⟦n⟧).IsStrictlyGE (p-n) := K.isStrictlyGE_shift p n (p-n) (by omega)
  exact DerivedCategory.subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE K (K⟦n⟧) p (p-n) (by omega)

theorem singleFree_commutativeDerivedEnd (p : ℤ) :
    HasCommutativeDerivedEnd ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S)) := by
  intro f g
  obtain ⟨f,rfl⟩ := (DerivedCategory.singleFunctor (ModuleCat S) p).map_surjective f
  obtain ⟨g,rfl⟩ := (DerivedCategory.singleFunctor (ModuleCat S) p).map_surjective g
  rw [←Functor.map_comp,←Functor.map_comp,regularEnd_comp_commute]

theorem supportedAt_commutativeDerivedEnd (K : CochainComplex (ModuleCat.{0} S) ℤ)
    (p : ℤ) (hs : SupportedAt K p) (e : K.X p ≅ ModuleCat.of S S) : HasCommutativeDerivedEnd K := by
  let f := supportedAtSingleIso K p hs ≪≫ (single (ModuleCat S) (ComplexShape.up ℤ) p).mapIso e
  exact commutativeDerivedEnd_of_iso ((DerivedCategory.Q (C := ModuleCat S)).mapIso f).symm
    (singleFree_commutativeDerivedEnd p)

theorem coordinateStalk_derived_not_isZero [Nontrivial S] (p : ℤ) :
    ¬IsZero ((DerivedCategory.Q (C := ModuleCat S)).obj (coordinateStalk S p)) := by
  intro hz
  apply coordinateStalk_not_isZero S p
  apply (IsZero.iff_id_eq_zero _).mpr
  apply supportedAt_derivedMap_injective (coordinateStalk S p) p (coordinateStalk_supported S p)
  exact hz.eq_of_src _ _

theorem coordinateStalk_noNegativeDerived (p : ℤ) : HasNoNegativeDerivedSelfHom (coordinateStalk S p) :=
  supportedAt_hasNoNegativeDerivedSelfHom _ p (coordinateStalk_supported S p)

theorem coordinateStalk_commutativeDerivedEnd (p : ℤ) : HasCommutativeDerivedEnd (coordinateStalk S p) :=
  supportedAt_commutativeDerivedEnd _ p (coordinateStalk_supported S p) (coordinateStalkComponentIso S p)

end
end MaoLuMinimalization

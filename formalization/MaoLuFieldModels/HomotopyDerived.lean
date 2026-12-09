import MaoLuRetracts.OrdinaryResolving
import MaoLuDerivedTensor.FieldProjective

namespace MaoLuFieldModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {k : Type} [Field k]
local instance fieldModelDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} k) :=
  HasDerivedCategory.standard _

/-- Every field complex is homotopy projective, with no degree bound. -/
theorem fieldHomotopyProjective (P : HomotopyCategory (ModuleCat.{0} k) (ComplexShape.up ℤ)) :
    MaoLuRetracts.HomotopyProjective P := by
  intro N hN
  obtain ⟨N,rfl⟩ := HomotopyCategory.quotient_obj_surjective N
  have hn := (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt N).mp hN
  have hz := MaoLuDerivedTensor.field_acyclic_zero_in_homotopy N hn
  exact subsingleton_of_forall_eq 0 (fun f => hz.eq_of_tgt f 0)

theorem field_Qh_map_bijective (P M : HomotopyCategory (ModuleCat.{0} k) (ComplexShape.up ℤ)) :
    Function.Bijective ((DerivedCategory.Qh (C := ModuleCat k)).map :
      (P⟶M)→((DerivedCategory.Qh (C := ModuleCat k)).obj P⟶(DerivedCategory.Qh (C := ModuleCat k)).obj M)) :=
  MaoLuRetracts.ordinaryProjective_Qh_map_bijective (fieldHomotopyProjective P)

instance field_Qh_full : (DerivedCategory.Qh (C := ModuleCat.{0} k)).Full where
  map_surjective {P M} := (field_Qh_map_bijective P M).surjective

instance field_Qh_faithful : (DerivedCategory.Qh (C := ModuleCat.{0} k)).Faithful where
  map_injective {P M} := (field_Qh_map_bijective P M).injective

def fieldHomotopyDerivedEquivalence :
    HomotopyCategory (ModuleCat.{0} k) (ComplexShape.up ℤ)≌DerivedCategory (ModuleCat.{0} k) := by
  let Q := DerivedCategory.Qh (C := ModuleCat k)
  letI : Q.EssSurj := Localization.essSurj Q (HomotopyCategory.quasiIso (ModuleCat k) (ComplexShape.up ℤ))
  letI : Q.IsEquivalence := ⟨field_Qh_faithful,field_Qh_full,inferInstance⟩
  exact Q.asEquivalence

/-- The actual strict quasi-isomorphism is the forward map of this homotopy equivalence. -/
def fieldQuasiIsoHomotopyEquiv {K L : CochainComplex (ModuleCat.{0} k) ℤ}
    (f : K⟶L) [QuasiIso f] : HomotopyEquiv K L := by
  let Q := HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)
  let E := DerivedCategory.quotientCompQhIso (ModuleCat k)
  letI : IsIso ((DerivedCategory.Q (C := ModuleCat k)).map f) := inferInstance
  letI : IsIso ((DerivedCategory.Qh (C := ModuleCat k)).map (Q.map f)) :=
    (NatIso.isIso_map_iff E f).mpr inferInstance
  letI : IsIso (Q.map f) := isIso_of_reflects_iso (Q.map f) (DerivedCategory.Qh (C := ModuleCat k))
  let g : L⟶K := Classical.choose (Q.map_surjective (inv (Q.map f)))
  have hg : Q.map g=inv (Q.map f) := Classical.choose_spec (Q.map_surjective (inv (Q.map f)))
  exact {
    hom := f
    inv := g
    homotopyHomInvId := HomotopyCategory.homotopyOfEq _ _ (by
      rw [Q.map_comp,hg,IsIso.hom_inv_id,Q.map_id])
    homotopyInvHomId := HomotopyCategory.homotopyOfEq _ _ (by
      rw [Q.map_comp,hg,IsIso.inv_hom_id,Q.map_id]) }

end
end MaoLuFieldModels

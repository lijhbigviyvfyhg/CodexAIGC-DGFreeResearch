import MaoLuRightActions.OrdinaryActionData
import Mathlib.Algebra.Homology.Embedding.CochainComplex

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex Limits
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

instance ordinaryTruncLE_mono (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ) : Mono (K.ιTruncLE p) := by
  dsimp [CochainComplex.ιTruncLE]
  infer_instance

instance ordinaryTruncGE_epi (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ) : Epi (K.πTruncGE p) := by
  dsimp [CochainComplex.πTruncGE]
  infer_instance

def ordinaryTruncLE (p : ℤ) : CochainComplex (ModuleCat.{0} S) ℤ ⥤ CochainComplex (ModuleCat.{0} S) ℤ :=
  (ComplexShape.embeddingUpIntLE p).truncLEFunctor (ModuleCat S)

def ordinaryTruncGE (p : ℤ) : CochainComplex (ModuleCat.{0} S) ℤ ⥤ CochainComplex (ModuleCat.{0} S) ℤ :=
  (ComplexShape.embeddingUpIntGE p).truncGEFunctor (ModuleCat S)

instance ordinaryTruncLE_additive (p : ℤ) : (ordinaryTruncLE (S := S) p).Additive where
  map_add {K L} f g := by
    apply (cancel_mono (L.ιTruncLE p)).1
    change CochainComplex.truncLEMap (f+g) p ≫ L.ιTruncLE p =
      (CochainComplex.truncLEMap f p+CochainComplex.truncLEMap g p) ≫ L.ιTruncLE p
    simp only [Preadditive.add_comp,CochainComplex.ιTruncLE_naturality,Preadditive.comp_add]

instance ordinaryTruncGE_additive (p : ℤ) : (ordinaryTruncGE (S := S) p).Additive where
  map_add {K L} f g := by
    apply (cancel_epi (K.πTruncGE p)).1
    change K.πTruncGE p ≫ CochainComplex.truncGEMap (f+g) p =
      K.πTruncGE p ≫ (CochainComplex.truncGEMap f p+CochainComplex.truncGEMap g p)
    simp only [Preadditive.comp_add,CochainComplex.πTruncGE_naturality,Preadditive.add_comp]

theorem truncLE_scalar (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ) (s : S) :
    CochainComplex.truncLEMap (s • 𝟙 K) p = s • 𝟙 (K.truncLE p) := by
  apply (cancel_mono (K.ιTruncLE p)).1
  rw [CochainComplex.ιTruncLE_naturality]
  simp only [Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp]

theorem truncGE_scalar (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ) (s : S) :
    CochainComplex.truncGEMap (s • 𝟙 K) p = s • 𝟙 (K.truncGE p) := by
  apply (cancel_epi (K.πTruncGE p)).1
  rw [CochainComplex.πTruncGE_naturality]
  simp only [Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp]

def OrdinaryActionData.truncLE {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ) : OrdinaryActionData (R := R) (K.truncLE p) where
  action := (functorEndRingHom (ordinaryTruncLE p) K).comp D.action
  base r := by
    change CochainComplex.truncLEMap (D.action (algebraMap R S r)) p=_
    rw [D.base,truncLE_scalar]

def OrdinaryActionData.truncGE {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ) : OrdinaryActionData (R := R) (K.truncGE p) where
  action := (functorEndRingHom (ordinaryTruncGE p) K).comp D.action
  base r := by
    change CochainComplex.truncGEMap (D.action (algebraMap R S r)) p=_
    rw [D.base,truncGE_scalar]

end
end MaoLuRightActions

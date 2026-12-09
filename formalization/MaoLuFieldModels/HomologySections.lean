import MaoLuFieldModels.ZeroComplex
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Homology.QuasiIso

namespace MaoLuFieldModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
variable {k : Type} [Field k]

def homologyComplex (K : CochainComplex (ModuleCat.{0} k) ℤ) : CochainComplex (ModuleCat.{0} k) ℤ :=
  zeroComplex (fun i => K.homology i)

def homologySection (K : CochainComplex (ModuleCat.{0} k) ℤ) (i : ℤ) :
    K.homology i⟶K.cycles i := by
  letI : Projective (K.homology i) := ModuleCat.projective_of_free (Module.Free.chooseBasis k _)
  exact Projective.factorThru (𝟙 (K.homology i)) (K.homologyπ i)

theorem homologySection_comp (K : CochainComplex (ModuleCat.{0} k) ℤ) (i : ℤ) :
    homologySection K i≫K.homologyπ i=𝟙 (K.homology i) := by
  letI : Projective (K.homology i) := ModuleCat.projective_of_free (Module.Free.chooseBasis k _)
  exact Projective.factorThru_comp _ _

def homologySectionMap (K : CochainComplex (ModuleCat.{0} k) ℤ) : homologyComplex K⟶K where
  f i := homologySection K i≫K.iCycles i
  comm' i j _ := by
    change (homologySection K i≫K.iCycles i)≫K.d i j=0≫(homologySection K j≫K.iCycles j)
    rw [zero_comp,Category.assoc,K.iCycles_d,comp_zero]

theorem homologySectionMap_cycles (K : CochainComplex (ModuleCat.{0} k) ℤ) (i : ℤ) :
    cyclesMap (homologySectionMap K) i=(homologyComplex K).iCycles i≫homologySection K i := by
  apply (cancel_mono (K.iCycles i)).mp
  rw [cyclesMap_i]
  rfl

theorem homologySectionMap_homology (K : CochainComplex (ModuleCat.{0} k) ℤ) (i : ℤ) :
    homologyMap (homologySectionMap K) i=(zeroComplexHomologyIso (fun j => K.homology j) i).hom := by
  apply (cancel_epi ((homologyComplex K).homologyπ i)).mp
  rw [homologyπ_naturality,homologySectionMap_cycles,Category.assoc,homologySection_comp]
  erw [Category.comp_id,zeroComplex_homologyπ_iso]
  rfl

instance homologySectionMap_quasiIso (K : CochainComplex (ModuleCat.{0} k) ℤ) :
    QuasiIso (homologySectionMap K) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap,homologySectionMap_homology]
  infer_instance

end
end MaoLuFieldModels

import DGAlgebra.ModuleConeDesc
import DGAlgebra.ModuleZero

/-! The cone of an identity has an explicit A-linear contraction. -/

universe u

open CategoryTheory Limits
open CochainComplex CochainComplex.HomComplex
open scoped ZeroObject

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleConeIdContraction (M : LeftModule A) :
    aLinearCochains (moduleCone (𝟙 M)) (moduleCone (𝟙 M)) (-1) :=
  moduleCochainComp (moduleConeSndCochain (𝟙 M)) (moduleConeInlCochain (𝟙 M)) (zero_add (-1))

theorem moduleConeIdContraction_δ (M : LeftModule A) :
    δ (-1) 0 (moduleConeIdContraction M).val = Cochain.ofHom (𝟙 (moduleCone (𝟙 M)).X) := by
  change δ (-1) 0 ((mappingCone.snd (𝟙 M.X)).comp (mappingCone.inl (𝟙 M.X))
    (zero_add (-1))) = Cochain.ofHom (𝟙 (mappingCone (𝟙 M.X)))
  rw [δ_comp _ _ (zero_add (-1)) 1 0 0 (by omega) rfl (by omega),
    mappingCone.δ_inl, mappingCone.δ_snd]
  simp only [Category.id_comp, Cochain.comp_id, Cochain.neg_comp,
    Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
  rw [add_comm, mappingCone.id]

theorem moduleConeId_nullHomotopic (M : LeftModule A) :
    ModuleHomotopic (𝟙 (moduleCone (𝟙 M))) 0 := by
  refine ⟨moduleConeIdContraction M, ?_⟩
  simpa only [leftModule_zero_hom, Cochain.ofHom_zero, sub_zero] using moduleConeIdContraction_δ M

theorem homotopyConeId_isZero (M : LeftModule A) :
    IsZero ((toModuleHomotopy A).obj (moduleCone (𝟙 M))) := by
  apply (IsZero.iff_id_eq_zero _).2
  have h := (toModuleHomotopy_map_eq_iff A _ _).2 (moduleConeId_nullHomotopic M)
  simpa using h

def homotopyConeIdIsoZero (M : LeftModule A) :
    (toModuleHomotopy A).obj (moduleCone (𝟙 M)) ≅ 0 :=
  (homotopyConeId_isZero M).isoZero

end DGAlgebra

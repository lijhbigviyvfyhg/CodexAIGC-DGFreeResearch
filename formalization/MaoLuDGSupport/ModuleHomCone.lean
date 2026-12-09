import MaoLuDGSupport.ModuleConeCochainDecomposition
import DGAlgebra.ModuleHomEnrichment

/-! The actual A-linear Hom complex carries mapping cones to mapping cones. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def complexConeComponentLinearEquiv {K L : Complex.{u, u} R} (f : K ⟶ L) (q : ℤ) :
    (mappingCone f).X q ≃ₗ[R] K.X (q + 1) × L.X q where
  toFun x := ⟨(mappingCone.fst f).val.v q (q + 1) rfl x,
    (mappingCone.snd f).v q q (add_zero q) x⟩
  invFun x := (mappingCone.inl f).v (q + 1) q (by omega) x.1 + (mappingCone.inr f).f q x.2
  left_inv x := by
    change ((mappingCone.fst f).val.v q (q + 1) rfl ≫
      (mappingCone.inl f).v (q + 1) q (by omega) +
      (mappingCone.snd f).v q q (add_zero q) ≫ (mappingCone.inr f).f q) x = x
    rw [mappingCone.id_X f q (q + 1) rfl]
    rfl
  right_inv x := by
    apply Prod.ext
    · change (mappingCone.fst f).val.v q (q + 1) rfl
        ((mappingCone.inl f).v (q + 1) q (by omega) x.1 + (mappingCone.inr f).f q x.2) = x.1
      simp only [map_add, ← ModuleCat.comp_apply, mappingCone.inl_v_fst_v,
        mappingCone.inr_f_fst_v, ModuleCat.id_apply]
      change x.1 + 0 = x.1
      exact add_zero _
    · change (mappingCone.snd f).v q q (add_zero q)
        ((mappingCone.inl f).v (q + 1) q (by omega) x.1 + (mappingCone.inr f).f q x.2) = x.2
      simp only [map_add, ← ModuleCat.comp_apply, mappingCone.inl_v_snd_v,
        mappingCone.inr_f_snd_v, ModuleCat.id_apply]
      change 0 + x.2 = x.2
      exact zero_add _
  map_add' x y := by
    apply Prod.ext <;> exact map_add _ _ _
  map_smul' r x := by
    apply Prod.ext <;> exact map_smul _ _ _

variable {A : Algebra R} (M : LeftModule A) {N P : LeftModule A}

theorem moduleHomConeInl_δ (f : N ⟶ P) :
    δ (-1) 0 (moduleHomPostcompHomogeneous M (moduleConeInlCochain f)) =
      Cochain.ofHom (moduleHomPostcomp M f ≫ moduleHomPostcomp M (moduleConeInr f)) := by
  have h := moduleHomPostcompHomogeneous_δ M (moduleConeInlCochain f)
  change δ (-1) 0 (moduleHomPostcompHomogeneous M (moduleConeInlCochain f)) =
    moduleHomPostcompHomogeneous M
      (moduleHomDifferential N (moduleCone f) (-1) 0 (moduleConeInlCochain f)) at h
  rw [moduleConeInl_δ] at h
  change δ (-1) 0 (moduleHomPostcompHomogeneous M (moduleConeInlCochain f)) =
    moduleHomPostcompHomogeneous M (strictMapToModuleCocycle (f ≫ moduleConeInr f)).val at h
  rw [moduleHomPostcompHomogeneous_ofHom] at h
  simpa only [moduleHomPostcomp_comp] using h

def moduleHomConeMap (f : N ⟶ P) :
    mappingCone (moduleHomPostcomp M f) ⟶ moduleHomComplex M (moduleCone f) :=
  mappingCone.desc (moduleHomPostcomp M f)
    (moduleHomPostcompHomogeneous M (moduleConeInlCochain f))
    (moduleHomPostcomp M (moduleConeInr f)) (moduleHomConeInl_δ M f)

theorem moduleHomConeMap_f_apply (f : N ⟶ P) (q : ℤ)
    (x : (mappingCone (moduleHomPostcomp M f)).X q) :
    (moduleHomConeMap M f).f q x =
      (moduleConeCochainLinearEquiv M f q).symm
        (complexConeComponentLinearEquiv (moduleHomPostcomp M f) q x) := by
  unfold moduleHomConeMap
  rw [mappingCone.desc_f _ _ _ _ q (q + 1) rfl]
  rfl

instance moduleHomConeMap_isIso (f : N ⟶ P) : IsIso (moduleHomConeMap M f) := by
  haveI (q : ℤ) : IsIso ((moduleHomConeMap M f).f q) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have h : (fun x => (moduleHomConeMap M f).f q x) =
        (moduleConeCochainLinearEquiv M f q).symm ∘
          complexConeComponentLinearEquiv (moduleHomPostcomp M f) q :=
      funext (moduleHomConeMap_f_apply M f q)
    change Function.Bijective (fun x => (moduleHomConeMap M f).f q x)
    rw [h]
    exact (moduleConeCochainLinearEquiv M f q).symm.bijective.comp
      (complexConeComponentLinearEquiv (moduleHomPostcomp M f) q).bijective
  exact HomologicalComplex.Hom.isIso_of_components _

def moduleHomConeIso (f : N ⟶ P) :
    mappingCone (moduleHomPostcomp M f) ≅ moduleHomComplex M (moduleCone f) :=
  asIso (moduleHomConeMap M f)

theorem moduleHomConeMap_inr (f : N ⟶ P) :
    mappingCone.inr (moduleHomPostcomp M f) ≫ moduleHomConeMap M f =
      moduleHomPostcomp M (moduleConeInr f) := by
  apply HomologicalComplex.Hom.ext
  funext q
  exact mappingCone.inr_f_desc_f _ _ _ _ q

end DGAlgebra

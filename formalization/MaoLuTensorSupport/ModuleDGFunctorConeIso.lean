import MaoLuTensorSupport.ModuleDGFunctorConeIdentities

universe u
open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A)

theorem inl_coneHom {M N : LeftModule A} (f : M ⟶ N) :
    (mappingCone.inl (F.toFunctor.map f)).comp (Cochain.ofHom (F.coneHom f)) (add_zero (-1)) =
      F.map (moduleConeInlCochain f) :=
  mappingCone.inl_desc _ _ _ _

theorem inr_coneHom {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (mappingCone.inr (F.toFunctor.map f))).comp
      (Cochain.ofHom (F.coneHom f)) (zero_add 0) =
        Cochain.ofHom (F.toFunctor.map (moduleConeInr f)) := by
  rw [← Cochain.ofHom_comp]
  exact congrArg Cochain.ofHom (mappingCone.inr_desc _ _ _ _)

theorem coneInv_fst {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (F.coneInv f)).comp (mappingCone.fst (F.toFunctor.map f)).val (zero_add 1) =
      F.map (moduleConeFstCochain f) :=
  mappingCone.lift_fst _ _ _ _

theorem coneInv_snd {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (F.coneInv f)).comp (mappingCone.snd (F.toFunctor.map f)) (zero_add 0) =
      F.map (moduleConeSndCochain f) :=
  mappingCone.lift_snd _ _ _ _

theorem coneHom_fst {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (F.coneHom f)).comp (F.map (moduleConeFstCochain f)) (zero_add 1) =
      (mappingCone.fst (F.toFunctor.map f)).val := by
  apply (mappingCone.ext_cochain_from_iff (F.toFunctor.map f) 0 1 rfl).2
  constructor
  · rw [← Cochain.comp_assoc_of_second_is_zero_cochain, F.inl_coneHom,
      F.cone_inl_fst, mappingCone.inl_fst]
  · rw [← Cochain.comp_assoc_of_first_is_zero_cochain, F.inr_coneHom,
      F.cone_inr_fst, mappingCone.inr_fst]

theorem coneHom_snd {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (F.coneHom f)).comp (F.map (moduleConeSndCochain f)) (zero_add 0) =
      mappingCone.snd (F.toFunctor.map f) := by
  apply (mappingCone.ext_cochain_from_iff (F.toFunctor.map f) (-1) 0 (by decide)).2
  constructor
  · rw [← Cochain.comp_assoc_of_second_is_zero_cochain, F.inl_coneHom,
      F.cone_inl_snd, mappingCone.inl_snd]
  · rw [← Cochain.comp_assoc_of_first_is_zero_cochain, F.inr_coneHom,
      F.cone_inr_snd, mappingCone.inr_snd]

theorem coneHom_inv_id {M N : LeftModule A} (f : M ⟶ N) :
    F.coneHom f ≫ F.coneInv f = 𝟙 _ := by
  apply Cochain.ofHom_injective
  rw [Cochain.ofHom_comp]
  apply (mappingCone.ext_cochain_to_iff (F.toFunctor.map f) 0 1 rfl).2
  constructor
  · rw [Cochain.comp_assoc_of_first_is_zero_cochain, F.coneInv_fst, F.coneHom_fst,
      Cochain.id_comp]
  · rw [Cochain.comp_assoc_of_first_is_zero_cochain, F.coneInv_snd, F.coneHom_snd,
      Cochain.id_comp]

theorem coneInv_hom_id {M N : LeftModule A} (f : M ⟶ N) :
    F.coneInv f ≫ F.coneHom f = 𝟙 _ := by
  apply Cochain.ofHom_injective
  rw [Cochain.ofHom_comp]
  change (Cochain.ofHom (mappingCone.lift _ _ _ _)).comp _ (add_zero 0) = _
  rw [mappingCone.ofHom_lift]
  simp only [mappingCone.liftCochain, Cochain.add_comp,
    Cochain.comp_assoc_of_third_is_zero_cochain, F.inl_coneHom, F.inr_coneHom]
  exact F.cone_identity f

def coneIso {M N : LeftModule A} (f : M ⟶ N) :
    mappingCone (F.toFunctor.map f) ≅ F.toFunctor.obj (moduleCone f) where
  hom := F.coneHom f
  inv := F.coneInv f
  hom_inv_id := F.coneHom_inv_id f
  inv_hom_id := F.coneInv_hom_id f

end DGAlgebra.ModuleDGFunctor

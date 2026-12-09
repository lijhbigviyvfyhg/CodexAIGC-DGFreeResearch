import MaoLuKoszulExact.ReuseContraBasic

open DGAlgebra

/-! Contravariant images of the full graded cone decomposition, including its signs. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

theorem map_identity (M : LeftModule A) :
    F.mapCochain M M 0 (strictMapToModuleCocycle (𝟙 M)).val =
      (strictMapToModuleCocycle (𝟙 (F.toFunctor.obj (Opposite.op M)))).val := by
  exact (F.map_ofHom (𝟙 M)).trans (congrArg (fun g => (strictMapToModuleCocycle g).val)
    (F.toFunctor.map_id (Opposite.op M)))

theorem coneFst_closed {M N : LeftModule A} (f : M ⟶ N) :
    moduleHomDifferential _ _ 1 2 (F.map (moduleConeFstCochain f)) = 0 := by
  rw [F.map_differential' (by decide)]
  have h : moduleHomDifferential (moduleCone f) M 1 2 (moduleConeFstCochain f) = 0 :=
    Subtype.ext ((mappingCone.fst f.hom).δ_eq_zero 2)
  rw [h]
  exact (F.mapCochain (moduleCone f) M 2).map_zero

theorem coneInl_differential {M N : LeftModule A} (f : M ⟶ N) :
    moduleHomDifferential _ _ (-1) 0 (F.map (moduleConeInlCochain f)) =
      (strictMapToModuleCocycle
        (F.toFunctor.map (moduleConeInr f).op ≫ F.toFunctor.map f.op)).val := by
  rw [F.map_differential' (by decide), moduleConeInl_δ]
  change F.map (strictMapToModuleCocycle (f ≫ moduleConeInr f)).val = _
  exact (F.map_ofHom (f ≫ moduleConeInr f)).trans
    (congrArg (fun g => (strictMapToModuleCocycle g).val)
      (F.toFunctor.map_comp (moduleConeInr f).op f.op))

theorem coneSnd_differential {M N : LeftModule A} (f : M ⟶ N) :
    moduleHomDifferential _ _ 0 1 (F.map (moduleConeSndCochain f)) +
      moduleCochainComp (strictMapToModuleCocycle (F.toFunctor.map f.op)).val
        (F.map (moduleConeFstCochain f)) (zero_add 1) = 0 := by
  have h : moduleHomDifferential (moduleCone f) N 0 1 (moduleConeSndCochain f) +
      moduleCochainComp (moduleConeFstCochain f) (strictMapToModuleCocycle f).val (add_zero 1) = 0 := by
    apply Subtype.ext
    change δ 0 1 (mappingCone.snd f.hom) +
      (mappingCone.fst f.hom).val.comp (Cochain.ofHom f.hom) (add_zero 1) = 0
    rw [mappingCone.δ_snd, neg_add_cancel]
  have hf := congrArg (F.mapCochain (moduleCone f) N 1) h
  rw [F.map_differential' (by decide)]
  simpa only [map_add, F.map_comp, F.map_ofHom, map_zero, mul_zero,
    Int.negOnePow_zero, one_smul] using hf

theorem cone_fst_inl {M N : LeftModule A} (f : M ⟶ N) :
    moduleCochainComp (F.map (moduleConeFstCochain f)) (F.map (moduleConeInlCochain f))
      (add_neg_cancel 1) = -(strictMapToModuleCocycle (𝟙 (F.toFunctor.obj (Opposite.op M)))).val := by
  have h : moduleCochainComp (moduleConeInlCochain f) (moduleConeFstCochain f)
      (neg_add_cancel 1) = (strictMapToModuleCocycle (𝟙 M)).val :=
    Subtype.ext (mappingCone.inl_fst f.hom)
  have hc := F.map_comp (moduleConeInlCochain f) (moduleConeFstCochain f) (neg_add_cancel 1)
  rw [h, F.map_identity M] at hc
  simp only [Int.reduceMul, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul] at hc
  simpa only [neg_neg] using (congrArg Neg.neg hc).symm

theorem cone_snd_inl {M N : LeftModule A} (f : M ⟶ N) :
    moduleCochainComp (F.map (moduleConeSndCochain f)) (F.map (moduleConeInlCochain f))
      (zero_add (-1)) = 0 := by
  have h : moduleCochainComp (moduleConeInlCochain f) (moduleConeSndCochain f)
      (add_zero (-1)) = 0 := Subtype.ext (mappingCone.inl_snd f.hom)
  have hc := F.map_comp (moduleConeInlCochain f) (moduleConeSndCochain f) (add_zero (-1))
  rw [h, map_zero] at hc
  simpa only [mul_zero, Int.negOnePow_zero, one_smul] using hc.symm

theorem cone_fst_inr {M N : LeftModule A} (f : M ⟶ N) :
    moduleCochainComp (F.map (moduleConeFstCochain f))
      (strictMapToModuleCocycle (F.toFunctor.map (moduleConeInr f).op)).val (add_zero 1) = 0 := by
  have h : moduleCochainComp (strictMapToModuleCocycle (moduleConeInr f)).val
      (moduleConeFstCochain f) (zero_add 1) = 0 := Subtype.ext (mappingCone.inr_fst f.hom)
  have hc := F.map_comp (strictMapToModuleCocycle (moduleConeInr f)).val (moduleConeFstCochain f) (zero_add 1)
  rw [h, map_zero, F.map_ofHom] at hc
  simpa only [zero_mul, Int.negOnePow_zero, one_smul] using hc.symm

theorem cone_snd_inr {M N : LeftModule A} (f : M ⟶ N) :
    moduleCochainComp (F.map (moduleConeSndCochain f))
      (strictMapToModuleCocycle (F.toFunctor.map (moduleConeInr f).op)).val (zero_add 0) =
      (strictMapToModuleCocycle (𝟙 (F.toFunctor.obj (Opposite.op N)))).val := by
  have h : moduleCochainComp (strictMapToModuleCocycle (moduleConeInr f)).val
      (moduleConeSndCochain f) (zero_add 0) = (strictMapToModuleCocycle (𝟙 N)).val :=
    Subtype.ext (mappingCone.inr_snd f.hom)
  have hc := F.map_comp (strictMapToModuleCocycle (moduleConeInr f)).val (moduleConeSndCochain f) (zero_add 0)
  rw [h, F.map_identity N, F.map_ofHom (moduleConeInr f)] at hc
  simpa only [zero_mul, Int.negOnePow_zero, one_smul] using hc.symm

theorem cone_identity {M N : LeftModule A} (f : M ⟶ N) :
    -moduleCochainComp (F.map (moduleConeInlCochain f)) (F.map (moduleConeFstCochain f)) (neg_add_cancel 1) +
      moduleCochainComp (strictMapToModuleCocycle (F.toFunctor.map (moduleConeInr f).op)).val
        (F.map (moduleConeSndCochain f)) (zero_add 0) =
      (strictMapToModuleCocycle (𝟙 (F.toFunctor.obj (Opposite.op (moduleCone f))))).val := by
  have h : moduleCochainComp (moduleConeFstCochain f) (moduleConeInlCochain f) (add_neg_cancel 1) +
      moduleCochainComp (moduleConeSndCochain f) (strictMapToModuleCocycle (moduleConeInr f)).val
        (add_zero 0) = (strictMapToModuleCocycle (𝟙 (moduleCone f))).val :=
    Subtype.ext (mappingCone.id f.hom)
  have hc := congrArg (F.mapCochain (moduleCone f) (moduleCone f) 0) h
  rw [map_add, F.map_comp, F.map_comp, F.map_identity (moduleCone f)] at hc
  simpa only [F.map_ofHom, Int.reduceMul, Int.negOnePow_neg, Int.negOnePow_one,
    Units.neg_smul, one_smul, Int.negOnePow_zero] using hc

end MaoLuKoszulExact.ModuleDGContravariantToModule

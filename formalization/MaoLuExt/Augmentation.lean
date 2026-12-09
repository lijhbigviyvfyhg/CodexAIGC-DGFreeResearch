import MaoLuExt.HomBasis
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

namespace MaoLuExt
open MaoLuDG MaoLuResolution CategoryTheory HomologicalComplex DGAlgebra
open CategoryTheory.Limits
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

def augmentationLinear (i : Fin n) (q : ℤ) : zVectorPiece R n q →ₗ[R] trivialPiece R q where
  toFun v := ⟨augF i v.val,fun hq => augmentation_zDegree (v.property i) hq⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def augmentationChain (S : FiniteSemiFree D n) (i : Fin n)
    (hmin : ∀ v, augF i (S.delta v)=0) : (vectorModule S).X ⟶ (trivialModule D).X where
  f q := ModuleCat.ofHom (augmentationLinear i q)
  comm' p q hpq := by
    change p+1=q at hpq
    subst q
    change ModuleCat.ofHom (augmentationLinear i p) ≫ (trivialComplex R).d p (p+1)=
      (vectorComplex S).d p (p+1) ≫ ModuleCat.ofHom (augmentationLinear i (p+1))
    rw [trivialComplex_d (R:=R) p (p+1),comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change 0=augF i (((vectorComplex S).d p (p+1) v).val)
    rw [vectorComplex_d]
    exact (hmin v.val).symm

def augmentationModule (S : FiniteSemiFree D n) (i : Fin n)
    (hmin : ∀ v, augF i (S.delta v)=0) : vectorModule S ⟶ trivialModule D := by
  let f := augmentationChain S i hmin
  letI : IsMod_Hom (dgAlgebra D).X f := by
    apply (isModHom_iff_actionComponent f).mpr
    intro p q r h
    rw [vector_actionComponent,trivial_actionComponent]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a v
    apply Subtype.ext
    exact augmentation_action i a.val v.val
  exact ⟨f⟩

theorem first_basis_closed (S : FiniteSemiFree D n) (i : Fin n) (hi : i.val=0) :
    S.delta (Pi.single i 1)=0 := by
  funext j
  exact S.lower i j (by omega)

def unitLinear (i : Fin n) (q : ℤ) : trivialPiece R q →ₗ[R] zVectorPiece R n q where
  toFun r := ⟨scalarVector i r.val,by
    by_cases hq : q=0
    · subst q
      exact zVector_nat.mpr (scalarVector_degree i r.val)
    · rw [r.property hq,map_zero]; exact (zVectorPiece R n q).zero_mem⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def unitChain (S : FiniteSemiFree D n) (i : Fin n) (hi : i.val=0) : trivialComplex R ⟶ vectorComplex S where
  f q := ModuleCat.ofHom (unitLinear i q)
  comm' p q hpq := by
    change p+1=q at hpq
    subst q
    rw [trivialComplex_d (R:=R) p (p+1),zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    change (((vectorComplex S).d p (p+1)) ((unitLinear i p) r)).val=0
    rw [vectorComplex_d]
    exact S.delta_scalarVector i hi r.val

theorem unit_augmentation (S : FiniteSemiFree D n) (i : Fin n) (hi : i.val=0)
    (hmin : ∀ v, augF i (S.delta v)=0) : unitChain S i hi ≫ augmentationChain S i hmin=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  exact augF_scalarVector i r.val

theorem vector_exact_ne_zero (S : FiniteSemiFree D n)
    (hpos : ∀ q, 0<q → ∀ v, VectorDegree q v → S.delta v=0 → ∃ w, VectorDegree (q-1) w ∧ S.delta w=v)
    (q : ℤ) (hq : q≠0) : (vectorComplex S).ExactAt q := by
  rw [(vectorComplex S).exactAt_iff' (q-1) q (q+1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro v hv
  have hd : S.delta v.val=0 := by
    have he := congrArg Subtype.val hv
    change ((vectorComplex S).d q (q+1) v).val=0 at he
    simpa only [vectorComplex_d] using he
  by_cases hneg : q<0
  · refine ⟨0,?_⟩
    apply Subtype.ext
    simpa only [map_zero] using (zVector_negative hneg v.property).symm
  · have hposq : 0<q.toNat := by omega
    obtain ⟨w,hw,he⟩ := hpos q.toNat hposq v.val (fun i => (v.property i).1) hd
    have hw' : ZVectorDegree (q-1) w := by
      intro i
      exact ⟨by convert hw i using 1 <;> omega,by omega⟩
    refine ⟨⟨w,hw'⟩,?_⟩
    apply Subtype.ext
    change (((vectorDifferential S).d (q-1) q) ⟨w,hw'⟩).val=v.val
    simpa only [GradedDifferential.d,dif_pos (show q-1+1=q by omega)] using he

theorem trivial_exact_ne_zero (q : ℤ) (hq : q≠0) : (trivialComplex R).ExactAt q := by
  rw [(trivialComplex R).exactAt_iff' (q-1) q (q+1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro r _
  refine ⟨0,?_⟩
  change (trivialComplex R).d (q-1) q 0=r
  rw [trivialComplex_d]
  exact Subtype.ext (r.property hq).symm

def unitCycles (S : FiniteSemiFree D n) (i : Fin n) (hi : i.val=0) :
    trivialPiece R 0 →ₗ[R] LinearMap.ker ((vectorDifferential S).d 0 1) :=
  (unitLinear i 0).codRestrict _ (fun r => by
    apply Subtype.ext
    change (((vectorDifferential S).d 0 1) ((unitLinear i 0) r)).val=0
    exact ((vectorDifferential S).d_val 0 ((unitLinear i 0) r)).trans (S.delta_scalarVector i hi r.val))

theorem unitCycles_bijective (S : FiniteSemiFree D n) (i : Fin n) (hi : i.val=0)
    (hz : ∀ v, VectorDegree 0 v → S.delta v=0 → v=scalarVector i (augF i v)) :
    Function.Bijective (unitCycles S i hi) := by
  constructor
  · intro r s h
    apply Subtype.ext
    have he := congrArg (fun v => augF i v.val.val) h
    simpa [unitCycles,unitLinear] using he
  · intro v
    refine ⟨⟨augF i v.val.val,by simp [trivialPiece]⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (hz v.val.val (zVector_nat.mp v.val.property) (congrArg Subtype.val v.property)).symm

theorem unitChain_quasiIso_zero (S : FiniteSemiFree D n) (i : Fin n) (hi : i.val=0)
    (hz : ∀ v, VectorDegree 0 v → S.delta v=0 → v=scalarVector i (augF i v)) :
    QuasiIsoAt (unitChain S i hi) 0 := by
  rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
  let T := (vectorComplex S).sc' (-1) 0 1
  let φ : (trivialComplex R).sc' (-1) 0 1 ⟶ T :=
    (shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ) (-1) 0 1).map (unitChain S i hi)
  change ShortComplex.QuasiIso φ
  apply (ShortComplex.quasiIso_iff_isIso_liftCycles φ (by simp [φ]) (by simp [φ]) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have hv := zVector_negative (by decide : (-1 : ℤ)<0) v.property
    change S.delta v.val=0
    rw [hv,map_zero])).mpr
  let l := T.liftCycles φ.τ₂ (by rw [φ.comm₂₃]; simp)
  change IsIso l
  have hval : (l ≫ T.moduleCatCyclesIso.hom) ≫ T.moduleCatLeftHomologyData.i=φ.τ₂ := by
    simp [l,Category.assoc]
  have heq : l ≫ T.moduleCatCyclesIso.hom=ModuleCat.ofHom (unitCycles S i hi) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    exact congrArg (fun f => f r) hval
  haveI : IsIso (l ≫ T.moduleCatCyclesIso.hom) := by
    rw [heq]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (unitCycles_bijective S i hi hz)
  exact IsIso.of_isIso_comp_right l T.moduleCatCyclesIso.hom

theorem augmentationModule_quasiIso (S : FiniteSemiFree D n) (i : Fin n) (hi : i.val=0)
    (hmin : ∀ v, augF i (S.delta v)=0)
    (hz : ∀ v, VectorDegree 0 v → S.delta v=0 → v=scalarVector i (augF i v))
    (hpos : ∀ q, 0<q → ∀ v, VectorDegree q v → S.delta v=0 → ∃ w, VectorDegree (q-1) w ∧ S.delta w=v) :
    DGAlgebra.IsQuasiIso (augmentationModule S i hmin) := by
  haveI : QuasiIso (unitChain S i hi) := by
    rw [quasiIso_iff]
    intro q
    by_cases hq : q=0
    · subst q; exact unitChain_quasiIso_zero S i hi hz
    · exact (quasiIsoAt_iff_exactAt _ q (trivial_exact_ne_zero q hq)).mpr (vector_exact_ne_zero S hpos q hq)
  change QuasiIso (augmentationChain S i hmin)
  apply (quasiIso_iff_comp_left (unitChain S i hi) (augmentationChain S i hmin)).mp
  rw [unit_augmentation S i hi hmin]
  infer_instance

abbrev dgAugmentation1 (R : Type) [CommRing R] := augmentationModule (semiFree1 R) 0 (augF_df1 0)
abbrev dgAugmentation2 (R : Type) [CommRing R] := augmentationModule (semiFree2 R) 0 (augF_df2 0)

theorem dgAugmentation1_quasiIso (R : Type) [CommRing R] : DGAlgebra.IsQuasiIso (dgAugmentation1 R) :=
  augmentationModule_quasiIso (semiFree1 R) 0 rfl (augF_df1 0) zero_cycles1 (fun _ h => positive_cycles1 h)
theorem dgAugmentation2_quasiIso (R : Type) [CommRing R] : DGAlgebra.IsQuasiIso (dgAugmentation2 R) :=
  augmentationModule_quasiIso (semiFree2 R) 0 rfl (augF_df2 0) zero_cycles2 (fun _ h => positive_cycles2 h)

end
end MaoLuExt

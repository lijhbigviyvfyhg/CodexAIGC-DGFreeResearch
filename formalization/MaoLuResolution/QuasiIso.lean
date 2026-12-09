import MaoLuResolution.Cohomology
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Abelian

namespace MaoLuResolution
open MaoLuDG CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {R : Type} [CommRing R] {n : ℕ} {D : DGData R}

abbrev trivialComplex (R : Type) [CommRing R] :=
  (CochainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R R)

namespace FiniteSemiFree
variable (S : FiniteSemiFree D n) (i : Fin n) (hi : i.val=0)

theorem delta_scalarVector (hi : i.val=0) (r : R) : S.delta (scalarVector i r)=0 := by
  have hb : S.delta (Pi.single i 1)=0 := by
    have h:=S.lower i
    rw [hi,cellFiltration_zero] at h
    exact h
  have hs : scalarVector i r=r • Pi.single i (1 : A R) := by
    change cell i (algebraMap R (A R) r)=r • Pi.single i (1 : A R)
    rw [show algebraMap R (A R) r=r • (1 : A R) by simp [Algebra.smul_def],map_smul]
    rfl
  rw [hs,map_smul,hb,smul_zero]

def unit0 : R →ₗ[R] vectorPiece R n 0 :=
  (scalarVector i).codRestrict _ (scalarVector_degree i)

def unitMap : trivialComplex R ⟶ S.complex :=
  (CochainComplex.fromSingle₀Equiv S.complex (ModuleCat.of R R)).symm
    ⟨ModuleCat.ofHom (unit0 i),by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      apply Subtype.ext
      exact S.delta_scalarVector i hi r⟩

@[simp] theorem unitMap_f0 : (S.unitMap i hi).f 0=ModuleCat.ofHom (unit0 i) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

def augmentationMap : S.complex ⟶ trivialComplex R :=
  (CochainComplex.toSingle₀Equiv S.complex (ModuleCat.of R R)).symm
    (ModuleCat.ofHom ((augF i).comp (vectorPiece R n 0).subtype))

@[simp] theorem augmentationMap_f0 : (S.augmentationMap i).f 0=
    ModuleCat.ofHom ((augF i).comp (vectorPiece R n 0).subtype) :=
  CochainComplex.toSingle₀Equiv_symm_apply_f_zero _

theorem unit_augmentation : S.unitMap i hi ≫ S.augmentationMap i=𝟙 (trivialComplex R) := by
  apply (CochainComplex.fromSingle₀Equiv (trivialComplex R) (ModuleCat.of R R)).injective
  apply Subtype.ext
  change (S.unitMap i hi).f 0 ≫ (S.augmentationMap i).f 0=𝟙 (ModuleCat.of R R)
  simp only [unitMap_f0,augmentationMap_f0]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact augF_scalarVector (R:=R) i r

def cycleUnit : R →ₗ[R] LinearMap.ker (S.componentD 0) :=
  (unit0 i).codRestrict _ (fun r => by
    apply Subtype.ext
    exact S.delta_scalarVector i hi r)

theorem cycleUnit_bijective
    (hzero : ∀ x, VectorDegree 0 x → S.delta x=0 → x=scalarVector i (augF i x)) :
    Function.Bijective (S.cycleUnit i hi) := by
  constructor
  · intro r s h
    have h':scalarVector i r=scalarVector i s := congrArg (fun x : LinearMap.ker (S.componentD 0) => x.val.val) h
    simpa using congrArg (augF i) h'
  · intro x
    refine ⟨augF i x.val.val,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (hzero x.val.val x.val.property (congrArg Subtype.val x.property)).symm

theorem exact_positive
    (hpos : ∀ q, 0<q → ∀ x, VectorDegree q x → S.delta x=0 → ∃ v, VectorDegree (q-1) v ∧ S.delta v=x)
    (q : ℕ) : S.complex.ExactAt (q+1) := by
  rw [S.complex.exactAt_iff' q (q+1) (q+2) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  change (S.complex.d (q+1) (q+2)) x=0 at hx
  have hx'' : (S.complex.d (q+1) ((q+1)+1)) x=0 := by simpa only [Nat.add_assoc] using hx
  have hx' : S.componentD (q+1) x=0 := by
    simpa only [complex,CochainComplex.of_d] using hx''
  obtain ⟨v,hv,he⟩:=hpos (q+1) (by omega) x.val x.property (congrArg Subtype.val hx')
  have hv' : VectorDegree q v := by simpa using hv
  refine ⟨⟨v,hv'⟩,?_⟩
  change (S.complex.d q (q+1)) ⟨v,hv'⟩=x
  have he' : S.componentD q ⟨v,hv'⟩=x := Subtype.ext he
  simpa only [complex,CochainComplex.of_d] using he'

theorem unitMap_quasiIsoAt_zero
    (hzero : ∀ x, VectorDegree 0 x → S.delta x=0 → x=scalarVector i (augF i x)) :
    QuasiIsoAt (S.unitMap i hi) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff]
  let T:=S.complex.sc' 0 0 1
  let φ:((trivialComplex R).sc' 0 0 1) ⟶ T :=
    (HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℕ) 0 0 1).map (S.unitMap i hi)
  change ShortComplex.QuasiIso φ
  apply (ShortComplex.quasiIso_iff_isIso_liftCycles φ (by simp [φ]) (by simp [φ])
    (by change S.complex.d 0 0=0; exact S.complex.shape 0 0 (by simp))).mpr
  let l:=T.liftCycles φ.τ₂ (by rw [φ.comm₂₃]; simp)
  change IsIso l
  have hval : (l ≫ T.moduleCatCyclesIso.hom) ≫ T.moduleCatLeftHomologyData.i=φ.τ₂ := by
    simp [l,Category.assoc]
  have heq : l ≫ T.moduleCatCyclesIso.hom=ModuleCat.ofHom (S.cycleUnit i hi) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    have h:=congrArg (fun f : ModuleCat.of R R ⟶ T.X₂ => f.hom r) hval
    simpa only [φ,HomologicalComplex.shortComplexFunctor'_map_τ₂,unitMap_f0] using h
  haveI : IsIso (l ≫ T.moduleCatCyclesIso.hom) := by
    rw [heq]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (S.cycleUnit_bijective i hi hzero)
  exact IsIso.of_isIso_comp_right l T.moduleCatCyclesIso.hom

theorem unitMap_quasiIso
    (hzero : ∀ x, VectorDegree 0 x → S.delta x=0 → x=scalarVector i (augF i x))
    (hpos : ∀ q, 0<q → ∀ x, VectorDegree q x → S.delta x=0 → ∃ v, VectorDegree (q-1) v ∧ S.delta v=x) :
    QuasiIso (S.unitMap i hi) := by
  rw [quasiIso_iff]
  intro q
  cases q with
  | zero => exact S.unitMap_quasiIsoAt_zero i hi hzero
  | succ q =>
    exact (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ q)).mpr (S.exact_positive hpos q)

include hi in
theorem augmentationMap_quasiIso
    (hzero : ∀ x, VectorDegree 0 x → S.delta x=0 → x=scalarVector i (augF i x))
    (hpos : ∀ q, 0<q → ∀ x, VectorDegree q x → S.delta x=0 → ∃ v, VectorDegree (q-1) v ∧ S.delta v=x) :
    QuasiIso (S.augmentationMap i) := by
  haveI := S.unitMap_quasiIso i hi hzero hpos
  apply (quasiIso_iff_comp_left (S.unitMap i hi) (S.augmentationMap i)).mp
  rw [S.unit_augmentation i hi]
  infer_instance

end FiniteSemiFree

abbrev augmentation1 (R : Type) [CommRing R] := (semiFree1 R).augmentationMap 0
abbrev augmentation2 (R : Type) [CommRing R] := (semiFree2 R).augmentationMap 0

theorem augmentation1_quasiIso (R : Type) [CommRing R] : QuasiIso (augmentation1 R) :=
  (semiFree1 R).augmentationMap_quasiIso 0 rfl zero_cycles1 (fun _ h => positive_cycles1 h)

theorem augmentation2_quasiIso (R : Type) [CommRing R] : QuasiIso (augmentation2 R) :=
  (semiFree2 R).augmentationMap_quasiIso 0 rfl zero_cycles2 (fun _ h => positive_cycles2 h)

theorem augmentation_action {n : ℕ} (i : Fin n) (a : A R) (v : F R n) :
    augF i (a • v)=augmentation R a*augF i v := by simp [augF,Pi.smul_apply,smul_eq_mul,map_mul]

end
end MaoLuResolution

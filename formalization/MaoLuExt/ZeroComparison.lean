import MaoLuExt.HomComparison
import MaoLuExt.ZeroEnd
import Mathlib.CategoryTheory.Linear.Basic

namespace MaoLuExt
open MaoLuDG MaoLuResolution CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

theorem cochain_vector_value (S : FiniteSemiFree D n) (p : ℤ)
    (f : aLinearCochains (vectorModule S) (vectorModule S) 0) (v : zVectorPiece R n p) :
    (f.val.v p p (add_zero p) v).val=
      ∑ j : Fin n,v.val j • (evaluateBasis S (vectorModule S) 0 f j).val := by
  have he : f.val.v p p (add_zero p) v=
      (fromBasisCochain S (vectorModule S) 0 (evaluateBasis S (vectorModule S) 0 f)).v p p (add_zero p) v :=
    congrArg (fun g : aLinearCochains (vectorModule S) (vectorModule S) 0 => g.val.v p p (add_zero p) v)
      (from_evaluateBasis S (vectorModule S) 0 f).symm
  rw [he,fromBasis_v]
  change (zVectorPiece R n p).subtype (∑ j : Fin n,
    (0*p).negOnePow • homogeneousAction (vectorModule S) p 0 p (add_zero p)
      (coefficient p j v) (evaluateBasis S (vectorModule S) 0 f j))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [zero_mul,Int.negOnePow_zero,one_smul]
  exact vector_homogeneousAction_val S p 0 p (add_zero p) (coefficient p j v) _

def fromImages (w : Fin n → F R n) : Module.End (A R) (F R n) where
  toFun v := ∑ j : Fin n,v j • w j
  map_add' v u := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a v := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem fromImages_degree (w : Fin n → F R n) (hw : ∀ j,ZVectorDegree 0 (w j))
    (p : ℤ) (v : F R n) (hv : ZVectorDegree p v) : ZVectorDegree p (fromImages w v) := by
  change (∑ j : Fin n,v j • w j) ∈ zVectorPiece R n p
  apply (zVectorPiece R n p).sum_mem
  intro j _
  simpa using zVector_smul (hv j) (hw j)

def zeroEndChain (S : FiniteSemiFree D n) (f : zeroEnd S) : vectorComplex S ⟶ vectorComplex S where
  f p := ModuleCat.ofHom
    {toFun := fun v => ⟨f.val v.val,f.property.1 p v.val v.property⟩
     map_add' _ _ := Subtype.ext (map_add _ _ _)
     map_smul' r v := Subtype.ext (f.val.map_smul_of_tower r v.val)}
  comm' p q hpq := by
    change p+1=q at hpq
    subst q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ((vectorComplex S).d p (p+1) ⟨f.val v.val,f.property.1 p _ v.property⟩).val=
      f.val (((vectorComplex S).d p (p+1) v).val)
    rw [vectorComplex_d,vectorComplex_d]
    exact f.property.2 v.val

def zeroEndCochain (S : FiniteSemiFree D n) (f : zeroEnd S) :
    aLinearCochains (vectorModule S) (vectorModule S) 0 :=
  fromBasis S (vectorModule S) 0 (fun j => ⟨f.val (Pi.single j 1),f.property.1 0 _ (zVector_basis j)⟩)

theorem zeroEndCochain_value (S : FiniteSemiFree D n) (f : zeroEnd S) (p : ℤ) (v : zVectorPiece R n p) :
    ((zeroEndCochain S f).val.v p p (add_zero p) v).val=f.val v.val := by
  rw [cochain_vector_value]
  simp only [zeroEndCochain,evaluate_fromBasis]
  have he := congrArg f.val (cell_sum v.val)
  simpa only [map_sum,aLinear_cell] using he

theorem zeroEndCochain_eq_ofHom (S : FiniteSemiFree D n) (f : zeroEnd S) :
    (zeroEndCochain S f).val=Cochain.ofHom (zeroEndChain S f) := by
  apply Cochain.ext
  intro p q h
  have hq : q=p := by omega
  cases hq
  rw [Cochain.ofHom_v]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact zeroEndCochain_value S f p v

theorem zeroEndCochain_closed (S : FiniteSemiFree D n) (f : zeroEnd S) :
    moduleHomDifferential (vectorModule S) (vectorModule S) 0 1 (zeroEndCochain S f)=0 := by
  apply Subtype.ext
  change δ 0 1 (zeroEndCochain S f).val=0
  rw [zeroEndCochain_eq_ofHom]
  exact δ_ofHom (zeroEndChain S f)

theorem zeroEndCochain_product (S : FiniteSemiFree D n) (f g : zeroEnd S) :
    moduleCochainComp (zeroEndCochain S g) (zeroEndCochain S f) (by decide)=
      zeroEndCochain S (f*g) := by
  apply Subtype.ext
  change (zeroEndCochain S g).val.comp (zeroEndCochain S f).val (by decide)=_
  rw [zeroEndCochain_eq_ofHom,zeroEndCochain_eq_ofHom,zeroEndCochain_eq_ofHom,
    ← Cochain.ofHom_comp]
  apply congrArg Cochain.ofHom
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  rfl

def zeroStrictMap (S : FiniteSemiFree D n) (f : zeroEnd S) : CategoryTheory.End (vectorModule S) :=
  moduleCocycleToStrictMap ⟨zeroEndCochain S f,zeroEndCochain_closed S f⟩

@[simp] theorem zeroStrictMap_hom (S : FiniteSemiFree D n) (f : zeroEnd S) :
    (zeroStrictMap S f).hom=zeroEndChain S f := by
  apply Cochain.ofHom_injective
  rw [zeroStrictMap,moduleCocycleToStrictMap_cochain,zeroEndCochain_eq_ofHom]

def zeroToStrict (S : FiniteSemiFree D n) : zeroEnd S →ₐ[R] CategoryTheory.End (vectorModule S) where
  toFun := zeroStrictMap S
  map_one' := by
    apply Mod_.hom_ext
    rw [zeroStrictMap_hom]
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    rfl
  map_mul' f g := by
    change zeroStrictMap S (f*g)=zeroStrictMap S g ≫ zeroStrictMap S f
    apply Mod_.hom_ext
    rw [Mod_.comp_hom',zeroStrictMap_hom,zeroStrictMap_hom,zeroStrictMap_hom]
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    rfl
  map_zero' := by
    apply Mod_.hom_ext
    rw [zeroStrictMap_hom,leftModule_zero_hom]
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    rfl
  map_add' f g := by
    apply Mod_.hom_ext
    rw [zeroStrictMap_hom,leftModule_add_hom,zeroStrictMap_hom,zeroStrictMap_hom]
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    rfl
  commutes' r := by
    change zeroStrictMap S (algebraMap R (zeroEnd S) r)=r • 𝟙 (vectorModule S)
    apply Mod_.hom_ext
    rw [zeroStrictMap_hom,leftModule_smul_hom]
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    rfl

theorem zeroToStrict_injective (S : FiniteSemiFree D n) : Function.Injective (zeroToStrict S) := by
  intro f g h
  apply Subtype.ext
  apply aLinear_basis_ext
  intro j
  have hh := congrArg (fun z : CategoryTheory.End (vectorModule S) => z.hom) h
  change (zeroStrictMap S f).hom=(zeroStrictMap S g).hom at hh
  rw [zeroStrictMap_hom,zeroStrictMap_hom] at hh
  exact congrArg (fun k => (k.f 0 (basisVector j)).val) hh

def strictToZero (S : FiniteSemiFree D n) (f : CategoryTheory.End (vectorModule S)) : zeroEnd S := by
  let z := (strictMapToModuleCocycle f).val
  let w : Fin n → F R n := fun j => (evaluateBasis S (vectorModule S) 0 z j).val
  let g := fromImages w
  have hg (p : ℤ) (v : zVectorPiece R n p) : g v.val=(f.hom.f p v).val := by
    have he := cochain_vector_value S p z v
    simpa only [z,strictMapToModuleCocycle,Cochain.ofHom_v,w,fromImages,g] using he.symm
  refine ⟨g,fromImages_degree w (fun j => (evaluateBasis S (vectorModule S) 0 z j).property),?_⟩
  have heq : S.delta.comp (g.restrictScalars R)=(g.restrictScalars R).comp S.delta := by
    apply cell_word_ext
    intro j u
    let v : zVectorPiece R n (u.length : ℤ) := ⟨cell j (word R u),zVector_nat.mpr (cell_degree j (inDegree_word u))⟩
    change S.delta (g v.val)=g (S.delta v.val)
    rw [hg]
    have hc := congrArg (fun k : (vectorComplex S).X (u.length : ℤ) ⟶ (vectorComplex S).X ((u.length : ℤ)+1) => (k v).val)
      (f.hom.comm (u.length : ℤ) ((u.length : ℤ)+1))
    change ((vectorComplex S).d (u.length : ℤ) ((u.length : ℤ)+1) (f.hom.f _ v)).val=
      (f.hom.f _ ((vectorComplex S).d _ _ v)).val at hc
    rw [vectorComplex_d] at hc
    rw [hc,← hg,vectorComplex_d]
  intro v
  exact DFunLike.congr_fun heq v

theorem strictToZero_value (S : FiniteSemiFree D n) (f : CategoryTheory.End (vectorModule S))
    (p : ℤ) (v : zVectorPiece R n p) : (strictToZero S f).val v.val=(f.hom.f p v).val := by
  have he := cochain_vector_value S p (strictMapToModuleCocycle f).val v
  simpa only [strictToZero,fromImages,strictMapToModuleCocycle,Cochain.ofHom_v] using he.symm

theorem zeroToStrict_surjective (S : FiniteSemiFree D n) : Function.Surjective (zeroToStrict S) := by
  intro f
  refine ⟨strictToZero S f,?_⟩
  change zeroStrictMap S (strictToZero S f)=f
  apply Mod_.hom_ext
  rw [zeroStrictMap_hom]
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact strictToZero_value S f p v

def zeroStrictEquiv (S : FiniteSemiFree D n) :
    zeroEnd S ≃ₐ[R] CategoryTheory.End (vectorModule S) :=
  AlgEquiv.ofBijective (zeroToStrict S) ⟨zeroToStrict_injective S,zeroToStrict_surjective S⟩

end
end MaoLuExt

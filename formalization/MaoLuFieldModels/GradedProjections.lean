import MaoLuFieldModels.GradedBasisCofan

namespace MaoLuFieldModels
open CategoryTheory CategoryTheory.Limits Module
noncomputable section
variable {k : Type} [Field k]

def gradedSingleProjection (p : ℤ) {V : GradedObject ℤ (ModuleCat.{0} k)} (f : V p⟶ModuleCat.of k k) :
    V⟶gradedUnit p := fun q =>
  if h : q=p then eqToHom (congrArg V h)≫f≫
    (GradedObject.singleObjApplyIsoOfEq p (ModuleCat.of k k) q h).inv
  else 0

theorem gradedSingleProjection_self (p : ℤ) {V : GradedObject ℤ (ModuleCat.{0} k)}
    (f : V p⟶ModuleCat.of k k) :
    gradedSingleProjection p f p≫(GradedObject.singleObjApplyIso p (ModuleCat.of k k)).hom=f := by
  simp [gradedSingleProjection,Category.assoc,GradedObject.singleObjApplyIso]

theorem graded_scalar_pair (p : ℤ) {V : GradedObject ℤ (ModuleCat.{0} k)}
    (f : ModuleCat.of k k⟶V p) (g : V p⟶ModuleCat.of k k) :
    ((GradedObject.singleObjApplyIso p (ModuleCat.of k k)).inv≫
      (gradedSingleMap p f p≫gradedSingleProjection p g p))≫
        (GradedObject.singleObjApplyIso p (ModuleCat.of k k)).hom=f≫g := by
  let e := GradedObject.singleObjApplyIso p (ModuleCat.of k k)
  have hL : e.inv≫gradedSingleMap p f p=f := gradedSingleMap_self p f
  have hR : gradedSingleProjection p g p≫e.hom=g := gradedSingleProjection_self p g
  calc
    _=(e.inv≫gradedSingleMap p f p)≫(gradedSingleProjection p g p≫e.hom) := by
      simp only [e,Category.assoc]
    _=f≫g := by rw [hL,hR]

def basisCoordinateMap (V : GradedObject ℤ (ModuleCat.{0} k)) (s : gradedBasisIndex V) :
    V s.1⟶ModuleCat.of k k := ModuleCat.ofHom ((Module.Free.chooseBasis k (V s.1)).coord s.2)

def gradedBasisπ (V : GradedObject ℤ (ModuleCat.{0} k)) (s : gradedBasisIndex V) :
    V⟶gradedBasisFamily V s := gradedSingleProjection s.1 (basisCoordinateMap V s)

theorem gradedBasis_pairing_self (V : GradedObject ℤ (ModuleCat.{0} k)) (s : gradedBasisIndex V) :
    gradedBasisι V s≫gradedBasisπ V s=𝟙 (gradedBasisFamily V s) := by
  classical
  apply gradedUnit_hom_ext s.1
  let e := GradedObject.singleObjApplyIso s.1 (ModuleCat.of k k)
  apply (cancel_epi e.inv).mp
  apply (cancel_mono e.hom).mp
  change (e.inv≫(gradedSingleMap s.1 (basisVectorMap V s) s.1≫
    gradedSingleProjection s.1 (basisCoordinateMap V s) s.1))≫e.hom=(e.inv≫𝟙 _)≫e.hom
  dsimp only [e]
  rw [graded_scalar_pair,Category.comp_id,Iso.inv_hom_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change basisCoordinateMap V s (basisVectorMap V s (1 : k))=1
  rw [basisVectorMap_one]
  change (Module.Free.chooseBasis k (V s.1)).coord s.2 (Module.Free.chooseBasis k (V s.1) s.2)=1
  simp [Basis.coord_apply]

theorem gradedBasis_pairing_other (V : GradedObject ℤ (ModuleCat.{0} k))
    (s t : gradedBasisIndex V) (hst : s≠t) : gradedBasisι V s≫gradedBasisπ V t=0 := by
  classical
  apply gradedUnit_hom_ext s.1
  by_cases hi : s.1=t.1
  · rcases s with ⟨i,j⟩
    rcases t with ⟨l,m⟩
    dsimp only at hi
    subst l
    have hjm : j≠m := fun h => hst (by subst m; rfl)
    let e := GradedObject.singleObjApplyIso i (ModuleCat.of k k)
    apply (cancel_epi e.inv).mp
    apply (cancel_mono e.hom).mp
    change (e.inv≫(gradedSingleMap i (basisVectorMap V ⟨i,j⟩) i≫
      gradedSingleProjection i (basisCoordinateMap V ⟨i,m⟩) i))≫e.hom=(e.inv≫0)≫e.hom
    dsimp only [e]
    rw [graded_scalar_pair,comp_zero,zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change basisCoordinateMap V ⟨i,m⟩ (basisVectorMap V ⟨i,j⟩ (1 : k))=0
    rw [basisVectorMap_one]
    change (Module.Free.chooseBasis k (V i)).coord m (Module.Free.chooseBasis k (V i) j)=0
    simp [Basis.coord_apply,hjm,Ne.symm hjm]
  · change gradedSingleMap s.1 (basisVectorMap V s) s.1≫
      gradedSingleProjection t.1 (basisCoordinateMap V t) s.1=0
    rw [gradedSingleProjection,dif_neg hi,comp_zero]

theorem gradedUnit_id_ne_zero (p : ℤ) : (𝟙 (gradedUnit (k := k) p))≠0 := by
  intro h
  let e := GradedObject.singleObjApplyIso p (ModuleCat.of k k)
  have he := congrArg (fun f : gradedUnit (k := k) p⟶gradedUnit p => e.inv≫f p≫e.hom) h
  change e.inv≫𝟙 (gradedUnit (k := k) p p)≫e.hom=e.inv≫0≫e.hom at he
  have hz : (𝟙 (ModuleCat.of k k) : ModuleCat.of k k⟶ModuleCat.of k k)=0 := by
    simpa only [Category.id_comp,Iso.inv_hom_id,comp_zero,zero_comp] using he
  exact one_ne_zero (congrArg (fun f : ModuleCat.of k k⟶ModuleCat.of k k => f (1 : k)) hz)

end
end MaoLuFieldModels

import MaoLuBimod.OppositeModule

namespace MaoLuBimod
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def leftAsRightAction {B : DGAlgebra.Algebra R} (M : DGAlgebra.LeftModule (opposite B)) :
    M.X ⊗ B.X ⟶ M.X := (β_ M.X B.X).hom ≫ DGAlgebra.actionMap M

@[simp] theorem leftAsRight_tmul {B : DGAlgebra.Algebra R}
    (M : DGAlgebra.LeftModule (opposite B)) (i j q : ℤ) (h : i+j=q)
    (m : M.X.X i) (b : B.X.X j) :
    (leftAsRightAction M).f q (tmul M.X B.X i j q h m b)=
      (i*j).negOnePow • leftElem (DGAlgebra.InternalModule.toBimodObj (opposite B) M)
        j i q (by omega) b m := by
  change (DGAlgebra.actionMap M).f q ((braidMap M.X B.X).f q (tmul M.X B.X i j q h m b))=_
  rw [braidMap_tmul,module_map_units]
  rfl

theorem leftAsRight_unit {B : DGAlgebra.Algebra R} (M : DGAlgebra.LeftModule (opposite B)) :
    M.X ◁ η[B.X] ≫ leftAsRightAction M=(ρ_ M.X).hom := by
  change M.X ◁ η[B.X] ≫ (β_ M.X B.X).hom ≫ DGAlgebra.actionMap M=_
  rw [BraidedCategory.braiding_naturality_right_assoc]
  have hu : η[(opposite B).X] ▷ M.X ≫ DGAlgebra.actionMap M=(λ_ M.X).hom :=
    Mod_Class.one_smul (M:=(opposite B).X) M.X
  rw [opposite_one] at hu
  rw [hu,braiding_leftUnitor]

theorem leftAsRight_assoc {B : DGAlgebra.Algebra R} (M : DGAlgebra.LeftModule (opposite B)) :
    M.X ◁ μ[B.X] ≫ leftAsRightAction M=
      (α_ M.X B.X B.X).inv ≫ leftAsRightAction M ▷ B.X ≫ leftAsRightAction M := by
  apply (cancel_epi (α_ M.X B.X B.X).hom).1
  simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  apply tensor3_hom_ext
  intro i j k q h m b c
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_assoc_hom',
    tmul_whiskerLeft,tmul_whiskerRight]
  change (leftAsRightAction M).f q
      (tmul M.X B.X i (j+k) q (by omega) m (mulElem B j k (j+k) rfl b c))=
    (leftAsRightAction M).f q
      (tmul M.X B.X (i+j) k q h
        ((leftAsRightAction M).f (i+j) (tmul M.X B.X i j (i+j) rfl m b)) c)
  simp only [leftAsRight_tmul,tmul_units_left,module_map_units,
    smul_smul]
  let L := DGAlgebra.InternalModule.toBimodObj (opposite B) M
  have he := leftElem_assoc' L k j i (j+k) (i+j) q (by omega) (by omega) (by omega) c b m
  rw [opposite_mulElem] at he
  rw [leftElem_units_left] at he
  have hs : (i*(j+k)).negOnePow=
      ((i*j).negOnePow*((i+j)*k).negOnePow)*(k*j).negOnePow := by
    simp only [← Int.negOnePow_add,Int.negOnePow_eq_iff]
    exact ⟨-(j*k),by ring⟩
  rw [hs, mul_smul]
  change _ • ((k*j).negOnePow • leftElem L (j+k) i q (by omega)
    (mulElem B j k (j+k) rfl b c) m)=_
  exact congrArg (fun x => ((i*j).negOnePow*((i+j)*k).negOnePow) • x) he

def leftAsRight {B : DGAlgebra.Algebra R} (M : DGAlgebra.LeftModule (opposite B)) :
    DGAlgebra.RightModule B where
  X := M.X
  actLeft := (λ_ M.X).hom
  one_actLeft := by change 𝟙 _ ▷ M.X ≫ (λ_ M.X).hom=_; simp
  left_assoc := by
    change (λ_ (𝟙_ (DGAlgebra.Complex R))).hom ▷ M.X ≫ (λ_ M.X).hom=
      (α_ _ _ _).hom ≫ (𝟙_ (DGAlgebra.Complex R)) ◁ (λ_ M.X).hom ≫ (λ_ M.X).hom
    monoidal_coherence
  actRight := leftAsRightAction M
  actRight_one := leftAsRight_unit M
  right_assoc := leftAsRight_assoc M
  middle_assoc := by
    change (λ_ M.X).hom ▷ B.X ≫ leftAsRightAction M=
      (α_ _ _ _).hom ≫ (𝟙_ (DGAlgebra.Complex R)) ◁ leftAsRightAction M ≫ (λ_ M.X).hom
    rw [leftUnitor_naturality,← Category.assoc]
    congr 1
    monoidal_coherence

def leftAsRightFunctor (B : DGAlgebra.Algebra R) :
    DGAlgebra.LeftModule (opposite B) ⥤ DGAlgebra.RightModule B where
  obj := leftAsRight
  map {M N} f := {
    hom := f.hom
    left_act_hom := (leftUnitor_naturality f.hom).symm
    right_act_hom := by
      change (β_ _ B.X).hom ≫ _ ≫ f.hom=f.hom ▷ B.X ≫ (β_ _ B.X).hom ≫ _
      have hf : DGAlgebra.actionMap M ≫ f.hom=B.X ◁ f.hom ≫ DGAlgebra.actionMap N :=
        IsMod_Hom.smul_hom (A:=(opposite B).X) (f:=f.hom)
      rw [hf,BraidedCategory.braiding_naturality_left_assoc] }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

theorem unitLeftAction {B : DGAlgebra.Algebra R} (M : DGAlgebra.RightModule B) :
    M.actLeft=(λ_ M.X).hom := by
  have h := M.one_actLeft
  change 𝟙 (𝟙_ (DGAlgebra.Complex R)) ▷ M.X ≫ M.actLeft=_ at h
  simpa only [id_whiskerRight,Category.id_comp] using h

def rightLeftIso {B : DGAlgebra.Algebra R} (M : DGAlgebra.RightModule B) :
    leftAsRight (rightAsLeft M) ≅ M :=
  Bimod.isoOfIso (Iso.refl M.X)
    (by change (λ_ M.X).hom ≫ 𝟙 M.X=(DGAlgebra.baseAlgebra R).X ◁ 𝟙 M.X ≫ M.actLeft
        rw [Category.comp_id,whiskerLeft_id,Category.id_comp,unitLeftAction])
    (by change (braidMap M.X B.X ≫ (braidMap B.X M.X ≫ M.actRight)) ≫ 𝟙 M.X=
          𝟙 M.X ▷ B.X ≫ M.actRight
        rw [Category.comp_id,id_whiskerRight,Category.id_comp,← Category.assoc,
          braidMap_involutive,Category.id_comp])

theorem leftRight_action {B : DGAlgebra.Algebra R}
    (M : DGAlgebra.LeftModule (opposite B)) :
    DGAlgebra.actionMap (rightAsLeft (leftAsRight M))=DGAlgebra.actionMap M := by
  change braidMap B.X M.X ≫ (braidMap M.X B.X ≫ DGAlgebra.actionMap M)=_
  rw [← Category.assoc,braidMap_involutive,Category.id_comp]

def leftRightIso {B : DGAlgebra.Algebra R} (M : DGAlgebra.LeftModule (opposite B)) :
    rightAsLeft (leftAsRight M) ≅ M where
  hom := Mod_.Hom.mk' (𝟙 M.X) (by
    change DGAlgebra.actionMap (rightAsLeft (leftAsRight M)) ≫ 𝟙 M.X=
      B.X ◁ 𝟙 M.X ≫ DGAlgebra.actionMap M
    exact (Category.comp_id _).trans ((leftRight_action M).trans (by
      rw [whiskerLeft_id,Category.id_comp])))
  inv := Mod_.Hom.mk' (𝟙 M.X) (by
    change DGAlgebra.actionMap M ≫ 𝟙 M.X=
      B.X ◁ 𝟙 M.X ≫ DGAlgebra.actionMap (rightAsLeft (leftAsRight M))
    exact (Category.comp_id _).trans ((leftRight_action M).symm.trans (by
      rw [whiskerLeft_id,Category.id_comp])))
  hom_inv_id := Mod_.hom_ext _ _ (Category.id_comp _)
  inv_hom_id := Mod_.hom_ext _ _ (Category.id_comp _)

def rightModuleEquivalence (B : DGAlgebra.Algebra R) :
    DGAlgebra.RightModule B ≌ DGAlgebra.LeftModule (opposite B) where
  functor := rightAsLeftFunctor (DGAlgebra.baseAlgebra R) B
  inverse := leftAsRightFunctor B
  unitIso := NatIso.ofComponents (fun M => (rightLeftIso M).symm) (by
    intro M N f
    apply Bimod.hom_ext
    change f.hom ≫ 𝟙 N.X=𝟙 M.X ≫ f.hom
    rw [Category.comp_id,Category.id_comp])
  counitIso := NatIso.ofComponents leftRightIso (by
    intro M N f
    apply Mod_.hom_ext
    change f.hom ≫ 𝟙 N.X=𝟙 M.X ≫ f.hom
    rw [Category.comp_id,Category.id_comp])

@[simp] theorem rightModuleEquivalence_map_hom (B : DGAlgebra.Algebra R)
    {M N : DGAlgebra.RightModule B} (f : M ⟶ N) :
    ((rightModuleEquivalence B).functor.map f).hom=f.hom := rfl

@[simp] theorem rightModuleEquivalence_inverse_map_hom (B : DGAlgebra.Algebra R)
    {M N : DGAlgebra.LeftModule (opposite B)} (f : M ⟶ N) :
    ((rightModuleEquivalence B).inverse.map f).hom=f.hom := rfl

end
end MaoLuBimod

import MaoLuDerivedTensor.EnvelopingRightFlat
import MaoLuBimod.DerivedEnvelopingEquivalence

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def forgetLeftActionObj {A B : DGAlgebra.Algebra R} (M : Bimod A B) : RightModule B where
  X := M.X
  actLeft := (λ_ M.X).hom
  one_actLeft := by change 𝟙 _ ▷ M.X ≫ (λ_ M.X).hom=_; simp
  left_assoc := by
    change (λ_ (𝟙_ (Complex R))).hom ▷ M.X ≫ (λ_ M.X).hom=
      (α_ _ _ _).hom ≫ (𝟙_ (Complex R)) ◁ (λ_ M.X).hom ≫ (λ_ M.X).hom
    monoidal_coherence
  actRight := M.actRight
  actRight_one := M.actRight_one
  right_assoc := M.right_assoc
  middle_assoc := by
    change (λ_ M.X).hom ▷ B.X ≫ M.actRight=
      (α_ _ _ _).hom ≫ (𝟙_ (Complex R)) ◁ M.actRight ≫ (λ_ M.X).hom
    rw [leftUnitor_naturality,← Category.assoc]
    congr 1
    monoidal_coherence

def forgetLeftAction (A B : DGAlgebra.Algebra R) : Bimod A B ⥤ RightModule B where
  obj := forgetLeftActionObj
  map f := {
    hom := f.hom
    left_act_hom := (leftUnitor_naturality f.hom).symm
    right_act_hom := f.right_act_hom }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

def fromEnvelopingRightIso {A B : DGAlgebra.Algebra R} (P : LeftModule (MaoLuBimod.enveloping A B)) :
    forgetLeftActionObj (MaoLuBimod.fromEnvelopingBimod P) ≅ envelopingRightModule P :=
  Iso.refl _

def tensorMap {A B C : DGAlgebra.Algebra R} {M M' : Bimod A B} {N N' : Bimod B C}
    (f : M ⟶ M') (g : N ⟶ N') : M.tensorBimod N ⟶ M'.tensorBimod N' :=
  Bimod.whiskerRight f N ≫ Bimod.whiskerLeft M' g

def underlyingTensorIso {A B C : DGAlgebra.Algebra R} (M : Bimod A B) (N : Bimod B C) :
    (M.tensorBimod N).X ≅ relativeTensor (forgetLeftActionObj M) ((MaoLuBimod.forgetRightAction B C).obj N) :=
  Iso.refl _

theorem underlyingTensorMap {A B C : DGAlgebra.Algebra R} {M M' : Bimod A B} {N N' : Bimod B C}
    (f : M ⟶ M') (g : N ⟶ N') :
    (tensorMap f g).hom=relativeTensorMap ((forgetLeftAction A B).map f)
      ((MaoLuBimod.forgetRightAction B C).map g) := by
  apply coequalizer.hom_ext
  simp only [tensorMap,Bimod.comp_hom']
  change coequalizer.π _ _ ≫ ((Bimod.whiskerRight f N).hom ≫ (Bimod.whiskerLeft M' g).hom)=_
  rw [← Category.assoc]
  dsimp only [Bimod.whiskerRight,Bimod.whiskerLeft]
  rw [ι_colimMap,parallelPairHom_app_one]
  rw [Category.assoc,ι_colimMap,parallelPairHom_app_one]
  rw [← Category.assoc,← tensorHom_def]
  exact (relativeTensorπ_map ((forgetLeftAction A B).map f)
    ((MaoLuBimod.forgetRightAction B C).map g)).symm

def IsBimoduleKFlat {A B : DGAlgebra.Algebra R} (M : Bimod A B) : Prop :=
  IsKFlat ((MaoLuBimod.forgetRightAction A B).obj M) ∧ IsRightKFlat (forgetLeftActionObj M)

variable {k : Type u} [Field k]

theorem bimodule_projective_kFlat {A B : DGAlgebra.Algebra k} (M : Bimod A B)
    (hM : MaoLuBimod.IsBimoduleKProjective M) : IsBimoduleKFlat M := by
  constructor
  · have h := enveloping_projective_left_kFlat A B (MaoLuBimod.toEnvelopingModule M) hM
    let e' : (restrictScalars (MaoLuBimod.envelopingLeftMap A B)).obj
        (MaoLuBimod.toEnvelopingModule M) ≅ (MaoLuBimod.forgetRightAction A B).obj M :=
      (MaoLuBimod.forgetRightAction A B).mapIso (MaoLuBimod.fromToIso M)
    exact isKFlat_of_moduleIso e' h
  · have h := enveloping_projective_right_kFlat A B (MaoLuBimod.toEnvelopingModule M) hM
    let e : envelopingRightModule (MaoLuBimod.toEnvelopingModule M) ≅ forgetLeftActionObj M :=
      (fromEnvelopingRightIso _).symm ≪≫ (forgetLeftAction A B).mapIso (MaoLuBimod.fromToIso M)
    exact isRightKFlat_of_iso e.symm h

theorem bimoduleResolution_kFlat {A B : DGAlgebra.Algebra k} (M : Bimod A B) :
    IsBimoduleKFlat (MaoLuBimod.bimoduleResolutionSource M) :=
  bimodule_projective_kFlat _ (MaoLuBimod.bimoduleResolution_projective M)

theorem tensorMap_quasiIso {A B C : DGAlgebra.Algebra R} {M M' : Bimod A B} {N N' : Bimod B C}
    (f : M ⟶ M') (g : N ⟶ N') (hf : QuasiIso f.hom) (hg : QuasiIso g.hom)
    (hN : IsBimoduleKFlat N) (hN' : IsBimoduleKFlat N') : QuasiIso (tensorMap f g).hom := by
  letI : HasDerivedCategory.{u+1} (ModuleCat.{u} R) := HasDerivedCategory.standard _
  rw [underlyingTensorMap]
  exact relativeTensorMap_quasiIso_of_left_flat _ _ hf hg hN.1 hN'.1

end
end MaoLuDerivedTensor

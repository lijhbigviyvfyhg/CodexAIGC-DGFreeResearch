import MaoLuBimod.EnvelopingAction

namespace MaoLuBimod
open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def unitMorphism (A : DGAlgebra.Algebra R) : 𝟙_ (DGAlgebra.Algebra R) ⟶ A where
  hom := η[A.X]
  is_mon_hom := {
    one_hom := Category.id_comp _
    mul_hom := (Mon_Class.one_mul_hom η[A.X]).symm }

def envelopingLeftMap (A B : DGAlgebra.Algebra R) : A ⟶ enveloping A B :=
  (ρ_ A).inv ≫ A ◁ unitMorphism (opposite B)

def envelopingRightMap (A B : DGAlgebra.Algebra R) : opposite B ⟶ enveloping A B :=
  (λ_ (opposite B)).inv ≫ unitMorphism A ▷ opposite B

@[simp] theorem envelopingLeftMap_hom (A B : DGAlgebra.Algebra R) :
    (envelopingLeftMap A B).hom=(ρ_ A.X).inv ≫ A.X ◁ η[B.X] := by
  change (ρ_ A.X).inv ≫ A.X ◁ η[(opposite B).X]=_
  rw [opposite_one]

@[simp] theorem envelopingRightMap_hom (A B : DGAlgebra.Algebra R) :
    (envelopingRightMap A B).hom=(λ_ B.X).inv ≫ η[A.X] ▷ B.X := rfl

theorem enveloping_recover_left {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    (envelopingLeftMap A B).hom ▷ M.X ≫ envelopingAction M=M.actLeft := by
  rw [envelopingLeftMap_hom,comp_whiskerRight,Category.assoc]
  change (ρ_ A.X).inv ▷ M.X ≫ (A.X ◁ η[B.X]) ▷ M.X ≫
    (α_ A.X B.X M.X).hom ≫ A.X ◁ rightAsLeftAction M ≫ M.actLeft=_
  rw [reassoc_of% (associator_naturality_middle A.X η[B.X] M.X),← whiskerLeft_comp_assoc]
  have hu : η[B.X] ▷ M.X ≫ rightAsLeftAction M=(λ_ M.X).hom := by
    simpa only [opposite_one] using rightAsLeft_unit M
  rw [hu]
  have hc : (ρ_ A.X).inv ▷ M.X ≫ (α_ A.X (𝟙_ (DGAlgebra.Complex R)) M.X).hom ≫
      A.X ◁ (λ_ M.X).hom=𝟙 (A.X ⊗ M.X) := by monoidal_coherence
  simpa only [Category.assoc,Category.id_comp] using congrArg (fun f => f ≫ M.actLeft) hc

theorem enveloping_recover_right {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    (envelopingRightMap A B).hom ▷ M.X ≫ envelopingAction M=rightAsLeftAction M := by
  rw [envelopingRightMap_hom,comp_whiskerRight,Category.assoc]
  change (λ_ B.X).inv ▷ M.X ≫ η[A.X] ▷ B.X ▷ M.X ≫
    (α_ A.X B.X M.X).hom ≫ A.X ◁ rightAsLeftAction M ≫ M.actLeft=_
  rw [reassoc_of% (associator_naturality_left η[A.X] B.X M.X),← whisker_exchange_assoc,M.one_actLeft]
  rw [leftUnitor_naturality]
  have hc : (λ_ B.X).inv ▷ M.X ≫ (α_ (𝟙_ (DGAlgebra.Complex R)) B.X M.X).hom ≫
      (λ_ (B.X ⊗ M.X)).hom=𝟙 (B.X ⊗ M.X) := by monoidal_coherence
  simpa only [Category.assoc,Category.id_comp] using congrArg (fun f => f ≫ rightAsLeftAction M) hc

instance toEnveloping_faithful (A B : DGAlgebra.Algebra R) : (toEnvelopingFunctor A B).Faithful where
  map_injective := by
    intro M N f g h
    exact Bimod.hom_ext _ _ (congrArg Mod_.Hom.hom h)

def fromEnvelopingHom {A B : DGAlgebra.Algebra R} {M N : Bimod A B}
    (f : (toEnvelopingFunctor A B).obj M ⟶ (toEnvelopingFunctor A B).obj N) : M ⟶ N where
  hom := f.hom
  left_act_hom := by
    let g := (DGAlgebra.restrictScalars (envelopingLeftMap A B)).map f
    have hg : ((envelopingLeftMap A B).hom ▷ M.X ≫ envelopingAction M) ≫ f.hom=
        A.X ◁ f.hom ≫ (envelopingLeftMap A B).hom ▷ N.X ≫ envelopingAction N :=
      IsMod_Hom.smul_hom (A:=A.X) (f:=g.hom)
    rw [enveloping_recover_left,enveloping_recover_left] at hg
    exact hg
  right_act_hom := by
    let g := (DGAlgebra.restrictScalars (envelopingRightMap A B)).map f
    have hg : ((envelopingRightMap A B).hom ▷ M.X ≫ envelopingAction M) ≫ f.hom=
        B.X ◁ f.hom ≫ (envelopingRightMap A B).hom ▷ N.X ≫ envelopingAction N :=
      IsMod_Hom.smul_hom (A:=(opposite B).X) (f:=g.hom)
    rw [enveloping_recover_right,enveloping_recover_right] at hg
    change (β_ B.X M.X).hom ≫ M.actRight ≫ f.hom=B.X ◁ f.hom ≫ (β_ B.X N.X).hom ≫ N.actRight at hg
    have hn : B.X ◁ f.hom ≫ (β_ B.X N.X).hom=(β_ B.X M.X).hom ≫ f.hom ▷ B.X :=
      BraidedCategory.braiding_naturality_right B.X (show M.X ⟶ N.X from f.hom)
    rw [reassoc_of% hn] at hg
    exact (cancel_epi (β_ B.X M.X).hom).1 hg

instance toEnveloping_full (A B : DGAlgebra.Algebra R) : (toEnvelopingFunctor A B).Full where
  map_surjective f := ⟨fromEnvelopingHom f,Mod_.hom_ext _ _ rfl⟩

end
end MaoLuBimod

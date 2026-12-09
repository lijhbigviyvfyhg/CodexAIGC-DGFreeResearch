import MaoLuScalar.Restriction

namespace MaoLuScalar
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def scalarBimodule (f : A ⟶ B) : Bimod B A :=
  Restriction.restrictRightObj f (Bimod.regular B)

def extendObj (f : A ⟶ B) (M : LeftModule A) : LeftModule B :=
  InternalModule.fromBimodObj B ((scalarBimodule f).tensorBimod (InternalModule.toBimodObj A M))

def extendMap (f : A ⟶ B) {M N : LeftModule A} (g : M ⟶ N) : extendObj f M ⟶ extendObj f N :=
  (InternalModule.fromBimod B).map
    (Bimod.whiskerLeft (scalarBimodule f) ((InternalModule.toBimod A).map g))

def extendScalars (f : A ⟶ B) : LeftModule A ⥤ LeftModule B where
  obj := extendObj f
  map := extendMap f
  map_id M := by
    apply Mod_.hom_ext
    change (Bimod.whiskerLeft (scalarBimodule f) ((InternalModule.toBimod A).map (𝟙 M))).hom=𝟙 _
    rw [CategoryTheory.Functor.map_id,Bimod.whiskerLeft_id_bimod]
    rfl
  map_comp g h := by
    apply Mod_.hom_ext
    change (Bimod.whiskerLeft (scalarBimodule f) ((InternalModule.toBimod A).map (g ≫ h))).hom=_
    rw [CategoryTheory.Functor.map_comp,Bimod.whiskerLeft_comp_bimod]
    rfl

def extensionπ (f : A ⟶ B) (M : LeftModule A) : B.X ⊗ M.X ⟶ (extendObj f M).X :=
  coequalizer.π _ _

@[reassoc]
theorem extensionπ_map (f : A ⟶ B) {M N : LeftModule A} (g : M ⟶ N) :
    extensionπ f M ≫ (extendMap f g).hom=(B.X ◁ g.hom) ≫ extensionπ f N := by
  exact balancedTensorWhiskerLeft_π (scalarBimodule f) ((InternalModule.toBimod A).map g)

@[reassoc]
theorem extensionπ_action (f : A ⟶ B) (M : LeftModule A) :
    (B.X ◁ extensionπ f M) ≫ actionMap (extendObj f M)=
      (α_ B.X B.X M.X).inv ≫ (μ[B.X] ▷ M.X) ≫ extensionπ f M :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft _ _

def extensionUnitHom (f : A ⟶ B) (M : LeftModule A) : M.X ⟶ (extendObj f M).X :=
  (λ_ M.X).inv ≫ (η[B.X] ▷ M.X) ≫ extensionπ f M

def extensionCounitHom (f : A ⟶ B) (N : LeftModule B) :
    (extendObj f ((restrictScalars f).obj N)).X ⟶ N.X :=
  coequalizer.desc (actionMap N) (by
    change ((B.X ◁ f.hom ≫ μ[B.X]) ▷ N.X) ≫ actionMap N=
      (α_ B.X A.X N.X).hom ≫ B.X ◁ (f.hom ▷ N.X ≫ actionMap N) ≫ actionMap N
    have hm : (μ[B.X] ▷ N.X) ≫ actionMap N=
        (α_ B.X B.X N.X).hom ≫ B.X ◁ actionMap N ≫ actionMap N :=
      Mod_Class.mul_smul (M:=B.X) N.X
    rw [comp_whiskerRight,Category.assoc,hm]
    simp only [whiskerLeft_comp,Category.assoc]
    rw [← Category.assoc,associator_naturality_middle]
    simp only [Category.assoc])

@[reassoc (attr := simp)]
theorem extensionπ_counit (f : A ⟶ B) (N : LeftModule B) :
    extensionπ f ((restrictScalars f).obj N) ≫ extensionCounitHom f N=actionMap N :=
  coequalizer.π_desc _ _

def extensionCounit (f : A ⟶ B) (N : LeftModule B) :
    extendObj f ((restrictScalars f).obj N) ⟶ N :=
  Mod_.Hom.mk' (extensionCounitHom f N) (by
    haveI : Epi ((tensorLeft B.X).map (extensionπ f ((restrictScalars f).obj N))) := by
      dsimp only [extensionπ]
      infer_instance
    apply (cancel_epi ((tensorLeft B.X).map (extensionπ f ((restrictScalars f).obj N)))).1
    change (B.X ◁ extensionπ f ((restrictScalars f).obj N)) ≫
        (actionMap (extendObj f ((restrictScalars f).obj N)) ≫ extensionCounitHom f N)=
      (B.X ◁ extensionπ f ((restrictScalars f).obj N)) ≫
        B.X ◁ extensionCounitHom f N ≫ actionMap N
    rw [← Category.assoc,extensionπ_action,Category.assoc,Category.assoc,extensionπ_counit]
    rw [← whiskerLeft_comp_assoc,extensionπ_counit]
    have hm : (μ[B.X] ▷ N.X) ≫ actionMap N=
        (α_ B.X B.X N.X).hom ≫ B.X ◁ actionMap N ≫ actionMap N :=
      Mod_Class.mul_smul (M:=B.X) N.X
    change (α_ B.X B.X N.X).inv ≫ ((μ[B.X] ▷ N.X) ≫ actionMap N)=_
    rw [hm,Iso.inv_hom_id_assoc])

theorem extensionUnit_counit (f : A ⟶ B) (N : LeftModule B) :
    extensionUnitHom f ((restrictScalars f).obj N) ≫ (extensionCounit f N).hom=𝟙 N.X := by
  change ((λ_ N.X).inv ≫ (η[B.X] ▷ N.X) ≫ extensionπ f ((restrictScalars f).obj N)) ≫
    extensionCounitHom f N=_
  have hu : (η[B.X] ▷ N.X) ≫ actionMap N=(λ_ N.X).hom :=
    Mod_Class.one_smul (M:=B.X) N.X
  rw [Category.assoc,Category.assoc,extensionπ_counit,hu,Iso.inv_hom_id]

end
end MaoLuScalar

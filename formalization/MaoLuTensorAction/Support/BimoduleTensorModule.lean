import MaoLuScalarSupport.BimoduleTensorFunctor

universe u
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleTensorπ (P : Bimod A B) (N : LeftModule B) :
    P.X ⊗ N.X ⟶ ((bimoduleTensorModuleFunctor P).obj N).X := coequalizer.π _ _

instance bimoduleTensorπ_epi (P : Bimod A B) (N : LeftModule B) : Epi (bimoduleTensorπ P N) := by
  unfold bimoduleTensorπ
  infer_instance

instance bimoduleTensorLeftπ_epi (P : Bimod A B) (N : LeftModule B) (T : Complex.{u,u} R) :
    Epi ((tensorLeft T).map (bimoduleTensorπ P N)) := by
  unfold bimoduleTensorπ
  infer_instance

@[reassoc]
theorem bimoduleTensor_balanced (P : Bimod A B) (N : LeftModule B) :
    (P.actRight ▷ N.X) ≫ bimoduleTensorπ P N =
      (α_ P.X B.X N.X).hom ≫ (P.X ◁ actionMap N) ≫ bimoduleTensorπ P N :=
  coequalizer.condition _ _

@[reassoc]
theorem bimoduleTensor_action (P : Bimod A B) (N : LeftModule B) :
    (A.X ◁ bimoduleTensorπ P N) ≫ actionMap ((bimoduleTensorModuleFunctor P).obj N) =
      (α_ A.X P.X N.X).inv ≫ P.actLeft ▷ N.X ≫ bimoduleTensorπ P N :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft P (InternalModule.toBimodObj B N)

def bimoduleTensorProjection (P : Bimod A B) (N : LeftModule B) :
    InternalModule.rightTensor (InternalBimodule.toLeftModule P) N.X ⟶ (bimoduleTensorModuleFunctor P).obj N :=
  Mod_.Hom.mk' (bimoduleTensorπ P N) (by
    change ((α_ A.X P.X N.X).inv ≫ P.actLeft ▷ N.X) ≫ bimoduleTensorπ P N =
      (A.X ◁ bimoduleTensorπ P N) ≫ actionMap ((bimoduleTensorModuleFunctor P).obj N)
    simpa only [Category.assoc] using (bimoduleTensor_action P N).symm)

@[reassoc]
theorem bimoduleTensorπ_map (P : Bimod A B) {N N' : LeftModule B} (f : N ⟶ N') :
    bimoduleTensorπ P N ≫ ((bimoduleTensorModuleFunctor P).map f).hom =
      (P.X ◁ f.hom) ≫ bimoduleTensorπ P N' :=
  balancedTensorWhiskerLeft_π P ((InternalModule.toBimod B).map f)

def bimoduleTensorDesc (P : Bimod A B) (N : LeftModule B) {M : LeftModule A}
    (t : InternalModule.rightTensor (InternalBimodule.toLeftModule P) N.X ⟶ M)
    (ht : (P.actRight ▷ N.X) ≫ t.hom = (α_ P.X B.X N.X).hom ≫ (P.X ◁ actionMap N) ≫ t.hom) :
    (bimoduleTensorModuleFunctor P).obj N ⟶ M :=
  Mod_.Hom.mk' (coequalizer.desc t.hom (by simpa only [Category.assoc] using ht)) (by
    apply (cancel_epi ((tensorLeft A.X).map (bimoduleTensorπ P N))).1
    change (A.X ◁ bimoduleTensorπ P N) ≫ (actionMap ((bimoduleTensorModuleFunctor P).obj N) ≫ _) =
      (A.X ◁ bimoduleTensorπ P N) ≫ ((A.X ◁ _) ≫ actionMap M)
    rw [← Category.assoc, bimoduleTensor_action]
    simp only [Category.assoc]
    erw [coequalizer.π_desc]
    rw [← whiskerLeft_comp_assoc]
    erw [coequalizer.π_desc]
    have h := IsMod_Hom.smul_hom (A := A.X) (f := t.hom)
    change ((α_ A.X P.X N.X).inv ≫ P.actLeft ▷ N.X) ≫ t.hom =
      (A.X ◁ t.hom) ≫ actionMap M at h
    simpa only [Category.assoc] using h)

@[reassoc]
theorem bimoduleTensorπ_desc (P : Bimod A B) (N : LeftModule B) {M : LeftModule A}
    (t : InternalModule.rightTensor (InternalBimodule.toLeftModule P) N.X ⟶ M)
    (ht : (P.actRight ▷ N.X) ≫ t.hom = (α_ P.X B.X N.X).hom ≫ (P.X ◁ actionMap N) ≫ t.hom) :
    bimoduleTensorπ P N ≫ (bimoduleTensorDesc P N t ht).hom = t.hom :=
  coequalizer.π_desc _ _

end DGAlgebra

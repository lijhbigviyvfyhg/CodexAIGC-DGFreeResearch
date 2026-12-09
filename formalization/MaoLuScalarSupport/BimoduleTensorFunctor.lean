import MaoLuScalarSupport.InternalBimoduleRestriction
import MaoLuDGSupport.ComplexClosed
import DGAlgebra.ModuleRelativeTensorFunctor

open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra.InternalBimodule
variable {C : Type*} [Category C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A B D : Mon_ C}

def tensorLeft (P : Bimod B A) : Bimod A D ⥤ Bimod B D where
  obj := P.tensorBimod
  map := Bimod.whiskerLeft P
  map_id _ := Bimod.whiskerLeft_id_bimod
  map_comp f g := Bimod.whiskerLeft_comp_bimod P f g

end DGAlgebra.InternalBimodule

universe u
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleTensorModuleFunctor (P : Bimod B A) : LeftModule A ⥤ LeftModule B :=
  InternalModule.toBimod A ⋙ InternalBimodule.tensorLeft P ⋙ InternalModule.fromBimod B

def inductionBimodule (u : A ⟶ B) : Bimod B A :=
  InternalBimodule.restrictRightObj u (Bimod.regular B)

def inductionModuleFunctor (u : A ⟶ B) : LeftModule A ⥤ LeftModule B :=
  bimoduleTensorModuleFunctor (inductionBimodule u)

def inductionModule (u : A ⟶ B) (M : LeftModule A) : LeftModule B :=
  (inductionModuleFunctor u).obj M

def inductionModuleπ (u : A ⟶ B) (M : LeftModule A) : B.X ⊗ M.X ⟶ (inductionModule u M).X :=
  coequalizer.π _ _

@[reassoc]
theorem inductionModule_balanced (u : A ⟶ B) (M : LeftModule A) :
    ((B.X ◁ u.hom ≫ Mon_Class.mul (X := B.X)) ▷ M.X) ≫ inductionModuleπ u M =
      (α_ B.X A.X M.X).hom ≫ (B.X ◁ actionMap M) ≫ inductionModuleπ u M :=
  coequalizer.condition _ _

@[reassoc]
theorem inductionModuleπ_map (u : A ⟶ B) {M N : LeftModule A} (f : M ⟶ N) :
    inductionModuleπ u M ≫ ((inductionModuleFunctor u).map f).hom =
      (B.X ◁ f.hom) ≫ inductionModuleπ u N := by
  exact balancedTensorWhiskerLeft_π (inductionBimodule u) ((InternalModule.toBimod A).map f)

@[reassoc]
theorem inductionModule_action (u : A ⟶ B) (M : LeftModule A) :
    (B.X ◁ inductionModuleπ u M) ≫ actionMap (inductionModule u M) =
      (α_ B.X B.X M.X).inv ≫ (Mon_Class.mul (X := B.X) ▷ M.X) ≫ inductionModuleπ u M :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft (inductionBimodule u) (InternalModule.toBimodObj A M)

end DGAlgebra

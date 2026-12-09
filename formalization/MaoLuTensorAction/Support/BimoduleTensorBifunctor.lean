import MaoLuTensorAction.Support.BimoduleTensorStrength

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleTensorMap {P Q : Bimod B A} (f : P ⟶ Q) (M : LeftModule A) :
    (bimoduleTensorModuleFunctor P).obj M ⟶ (bimoduleTensorModuleFunctor Q).obj M :=
  (InternalModule.fromBimod B).map (Bimod.whiskerRight f (InternalModule.toBimodObj A M))

@[reassoc]
theorem bimoduleTensorπ_bimoduleTensorMap {P Q : Bimod B A} (f : P ⟶ Q) (M : LeftModule A) :
    bimoduleTensorπ P M ≫ (bimoduleTensorMap f M).hom = (f.hom ▷ M.X) ≫ bimoduleTensorπ Q M :=
  balancedTensorWhiskerRight_π f (InternalModule.toBimodObj A M)

def bimoduleTensorModuleNatTrans {P Q : Bimod B A} (f : P ⟶ Q) :
    bimoduleTensorModuleFunctor P ⟶ bimoduleTensorModuleFunctor Q where
  app := bimoduleTensorMap f
  naturality := by
    intro M N g
    apply Mod_.hom_ext
    apply (cancel_epi (bimoduleTensorπ P M)).1
    change bimoduleTensorπ P M ≫ (((bimoduleTensorModuleFunctor P).map g).hom ≫ (bimoduleTensorMap f N).hom) =
      bimoduleTensorπ P M ≫ ((bimoduleTensorMap f M).hom ≫ ((bimoduleTensorModuleFunctor Q).map g).hom)
    rw [bimoduleTensorπ_map_assoc P g, bimoduleTensorπ_bimoduleTensorMap_assoc f M,
      bimoduleTensorπ_bimoduleTensorMap f N, bimoduleTensorπ_map Q g, whisker_exchange_assoc]

theorem bimoduleTensorMap_id (P : Bimod B A) (M : LeftModule A) :
    bimoduleTensorMap (𝟙 P) M = 𝟙 ((bimoduleTensorModuleFunctor P).obj M) := by
  apply Mod_.hom_ext
  apply (cancel_epi (bimoduleTensorπ P M)).1
  rw [bimoduleTensorπ_bimoduleTensorMap]
  change (𝟙 P.X ▷ M.X) ≫ bimoduleTensorπ P M = bimoduleTensorπ P M ≫ 𝟙 _
  rw [id_whiskerRight, Category.id_comp, Category.comp_id]

theorem bimoduleTensorMap_comp {P Q S : Bimod B A} (f : P ⟶ Q) (g : Q ⟶ S) (M : LeftModule A) :
    bimoduleTensorMap (f ≫ g) M = bimoduleTensorMap f M ≫ bimoduleTensorMap g M := by
  apply Mod_.hom_ext
  apply (cancel_epi (bimoduleTensorπ P M)).1
  change bimoduleTensorπ P M ≫ (bimoduleTensorMap (f ≫ g) M).hom =
    bimoduleTensorπ P M ≫ ((bimoduleTensorMap f M).hom ≫ (bimoduleTensorMap g M).hom)
  rw [bimoduleTensorπ_bimoduleTensorMap, bimoduleTensorπ_bimoduleTensorMap_assoc,
    bimoduleTensorπ_bimoduleTensorMap]
  change ((f.hom ≫ g.hom) ▷ M.X) ≫ bimoduleTensorπ S M =
    (f.hom ▷ M.X) ≫ (g.hom ▷ M.X) ≫ bimoduleTensorπ S M
  rw [comp_whiskerRight, Category.assoc]

def bimoduleTensorModuleBifunctor (B A : Algebra R) : Bimod B A ⥤ LeftModule A ⥤ LeftModule B where
  obj := bimoduleTensorModuleFunctor
  map := bimoduleTensorModuleNatTrans
  map_id P := by
    apply NatTrans.ext
    funext M
    exact bimoduleTensorMap_id P M
  map_comp f g := by
    apply NatTrans.ext
    funext M
    exact bimoduleTensorMap_comp f g M

end DGAlgebra


import MaoLuCentralBimod.Fold

namespace MaoLuCentralBimod
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuConstantModules
open scoped Mon_Class
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem fold_left_hom : (envelopingLeftMap (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).hom ≫
    (envelopingFold (R := R) (S := S)).hom=𝟙 (constantAlgebra (R := R) S).X := by
  rw [envelopingLeftMap_hom]
  change (ρ_ (constantAlgebra (R := R) S).X).inv ≫
    (constantAlgebra (R := R) S).X ◁ η[(constantAlgebra (R := R) S).X] ≫ multiplication (constantAlgebra (R := R) S)=_
  rw [Mon_Class.mul_one,Iso.inv_hom_id]

theorem fold_left_split : envelopingLeftMap (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) ≫
    envelopingFold=𝟙 (constantAlgebra (R := R) S) := by
  apply (Mon_.forget (Complex R)).map_injective
  exact fold_left_hom

theorem fold_right_hom : (envelopingRightMap (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).hom ≫
    (envelopingFold (R := R) (S := S)).hom=𝟙 (constantAlgebra (R := R) S).X := by
  rw [envelopingRightMap_hom]
  change (λ_ (constantAlgebra (R := R) S).X).inv ≫
    η[(constantAlgebra (R := R) S).X] ▷ (constantAlgebra (R := R) S).X ≫ multiplication (constantAlgebra (R := R) S)=_
  rw [Mon_Class.one_mul,Iso.inv_hom_id]

def centralFunctor : LeftModule (constantAlgebra (R := R) S) ⥤
    Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) :=
  DGAlgebra.restrictScalars (envelopingFold (R := R) (S := S)) ⋙ fromEnvelopingFunctor _ _

def centralBimodule (M : LeftModule (constantAlgebra (R := R) S)) :
    Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) := centralFunctor.obj M

def centralUnderlyingIso : centralFunctor (R := R) (S := S) ⋙ Bimod.forget (constantAlgebra (R := R) S) ≅
    forgetModule (constantAlgebra (R := R) S) :=
  NatIso.ofComponents (fun M => Iso.refl M.X) (by
    intro M N f
    change f.hom ≫ 𝟙 N.X=𝟙 M.X ≫ f.hom
    rw [Category.comp_id,Category.id_comp])

theorem central_left_action (M : LeftModule (constantAlgebra (R := R) S)) :
    (centralBimodule M).actLeft=actionMap M := by
  change ((envelopingLeftMap (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).hom ▷ M.X) ≫
    ((envelopingFold (R := R) (S := S)).hom ▷ M.X) ≫ actionMap M=actionMap M
  rw [←Category.assoc,←comp_whiskerRight,fold_left_hom,id_whiskerRight,Category.id_comp]

def centralLeftIso (M : LeftModule (constantAlgebra (R := R) S)) :
    (forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).obj (centralBimodule M) ≅ M where
  hom := Mod_.Hom.mk' (𝟙 M.X) (by
    change (centralBimodule M).actLeft ≫ 𝟙 M.X=
      (constantAlgebra (R := R) S).X ◁ 𝟙 M.X ≫ actionMap M
    simp only [central_left_action,whiskerLeft_id,Category.id_comp]
    exact Category.comp_id _)
  inv := Mod_.Hom.mk' (𝟙 M.X) (by
    change actionMap M ≫ 𝟙 M.X=
      (constantAlgebra (R := R) S).X ◁ 𝟙 M.X ≫ (centralBimodule M).actLeft
    simp only [central_left_action,whiskerLeft_id,Category.comp_id,Category.id_comp])
  hom_inv_id := Mod_.hom_ext _ _ (Category.id_comp _)
  inv_hom_id := Mod_.hom_ext _ _ (Category.id_comp _)

def centralLeftNatIso : centralFunctor (R := R) (S := S) ⋙
    forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) ≅ 𝟭 _ :=
  NatIso.ofComponents centralLeftIso (by
    intro M N f
    apply Mod_.hom_ext
    change f.hom ≫ 𝟙 N.X=𝟙 M.X ≫ f.hom
    rw [Category.comp_id,Category.id_comp])

theorem centralFunctor_quasiIso_iff {M N : LeftModule (constantAlgebra (R := R) S)} (f : M ⟶ N) :
    QuasiIso ((centralFunctor (R := R) (S := S)).map f).hom ↔ QuasiIso f.hom := Iff.rfl

end
end MaoLuCentralBimod

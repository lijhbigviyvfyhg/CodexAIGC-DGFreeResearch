import MaoLuBimoduleBidual.Support.ModuleDGBimoduleLift
import MaoLuTensorAction.Support.ModuleDGNatTrans

/-! DG natural transformations retain the actual additional right action. -/

universe u
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra.ModuleDGNatTrans
variable {R : Type u} [CommRing R] {A B C : Algebra R}
  {F G : ModuleDGFunctorToModule A B} (τ : ModuleDGNatTrans F G)

theorem homComplexMap_naturality (M N : LeftModule A) :
    F.homComplexMap M N ≫ moduleHomPostcomp (F.toFunctor.obj M) (τ.toNatTrans.app N) =
      G.homComplexMap M N ≫ moduleHomPrecomp (τ.toNatTrans.app M) (G.toFunctor.obj N) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact τ.naturality f

def bimoduleApp (P : Bimod A C) : F.bimoduleObj P ⟶ G.bimoduleObj P :=
  moduleEndActionMap (τ.toNatTrans.app (InternalBimodule.toLeftModule P)) (by
    change ((bimoduleRightActionEndHom P).hom ≫ F.homComplexMap _ _) ≫
        moduleHomPostcomp _ (τ.toNatTrans.app _) =
      ((bimoduleRightActionEndHom P).hom ≫ G.homComplexMap _ _) ≫
        moduleHomPrecomp (τ.toNatTrans.app _) _
    rw [Category.assoc, τ.homComplexMap_naturality, Category.assoc])

def bimoduleNatTrans (C : Algebra R) : F.bimoduleFunctor C ⟶ G.bimoduleFunctor C where
  app := τ.bimoduleApp
  naturality {P Q} f := by
    have h := congrArg Mod_.Hom.hom (τ.toNatTrans.naturality (bimoduleLeftMap f))
    apply Bimod.hom_ext
    exact h

def bimoduleEnvelopingNatTrans (C : Algebra R) :
    F.bimoduleEnvelopingFunctor C ⟶ G.bimoduleEnvelopingFunctor C :=
  Functor.whiskerLeft (bimoduleEnvelopingEquivalence A C).inverse
    (Functor.whiskerRight (τ.bimoduleNatTrans C) (bimoduleEnvelopingEquivalence B C).functor)

def bimoduleLift (C : Algebra R) : ModuleDGNatTrans (F.bimoduleLift C) (G.bimoduleLift C) where
  toNatTrans := τ.bimoduleEnvelopingNatTrans C
  naturality {M N n} f := by
    have h := congrArg Subtype.val (τ.naturality
      (bimoduleLeftCochainLinearMap
        ((bimoduleEnvelopingEquivalence A C).inverse.obj M)
        ((bimoduleEnvelopingEquivalence A C).inverse.obj N) n (bimoduleInverseCochain f)))
    apply Subtype.ext
    exact h

end DGAlgebra.ModuleDGNatTrans

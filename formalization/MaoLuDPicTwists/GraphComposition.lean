import MaoLuDPicTwists.RightRestrictionTensor

namespace MaoLuDPicTwists
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open MaoLuQuasiIsoPicard
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B C : DGAlgebra.Algebra R}

def graphRestrictionCompIso (f : A ⟶ B) (g : B ⟶ C) :
    InternalBimodule.restrictRightObj f (graph g) ≅ graph (f ≫ g) :=
  Bimod.isoOfIso (Iso.refl _) (by
    change μ[C.X] ≫ 𝟙 C.X=C.X ◁ 𝟙 C.X ≫ μ[C.X]
    simp only [Category.comp_id,whiskerLeft_id,Category.id_comp]) (by
    change (C.X ◁ f.hom ≫ C.X ◁ g.hom ≫ μ[C.X]) ≫ 𝟙 C.X=
      (𝟙 C.X ▷ A.X) ≫ (C.X ◁ (f.hom ≫ g.hom) ≫ μ[C.X])
    simp only [Category.comp_id,id_whiskerRight,Category.id_comp,whiskerLeft_comp,Category.assoc])

def graphCompositionIso (f : A ⟶ B) (g : B ⟶ C) :
    (graph g).tensorBimod (graph f) ≅ graph (f ≫ g) :=
  rightRestrictionTensorIso f (graph g) (Bimod.regular B) ≪≫
    (InternalBimodule.restrictRight f).mapIso (Bimod.rightUnitorBimod (graph g)) ≪≫
      graphRestrictionCompIso f g

def graphIdIso (A : DGAlgebra.Algebra R) : graph (𝟙 A) ≅ Bimod.regular A :=
  Bimod.isoOfIso (Iso.refl _) (by
    change μ[A.X] ≫ 𝟙 A.X=A.X ◁ 𝟙 A.X ≫ μ[A.X]
    simp only [Category.comp_id,whiskerLeft_id,Category.id_comp]) (by
    change (A.X ◁ 𝟙 A.X ≫ μ[A.X]) ≫ 𝟙 A.X=(𝟙 A.X ▷ A.X) ≫ μ[A.X]
    simp only [whiskerLeft_id,id_whiskerRight,Category.id_comp,Category.comp_id])

def underlyingAlgebraIso (e : A ≅ B) : A.X ≅ B.X where
  hom := e.hom.hom
  inv := e.inv.hom
  hom_inv_id := congrArg (fun f : A ⟶ A => f.hom) e.hom_inv_id
  inv_hom_id := congrArg (fun f : B ⟶ B => f.hom) e.inv_hom_id

theorem algebraIso_quasiIso (e : A ≅ B) : QuasiIso e.hom.hom := by
  letI : IsIso e.hom.hom := (underlyingAlgebraIso e).isIso_hom
  infer_instance

end
end MaoLuDPicTwists

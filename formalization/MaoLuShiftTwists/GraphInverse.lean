import MaoLuShiftTwists.TensorFlatModel

namespace MaoLuShiftTwists
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open MaoLuBimod MaoLuDerivedTensor MaoLuQuasiIsoPicard MaoLuDPicTwists
open scoped Mon_Class
noncomputable section
variable {R : Type} [CommRing R] {A : DGAlgebra.Algebra R}

def reverseGraphAutIso (f : A ≅ A) : reverseGraph f.inv ≅ graph f.hom :=
  Bimod.isoOfIso (underlyingAlgebraIso f) (by
    change ((f.inv.hom ▷ A.X) ≫ multiplication A) ≫ f.hom.hom =
      (A.X ◁ f.hom.hom) ≫ multiplication A
    have hi : f.inv.hom ≫ f.hom.hom = 𝟙 A.X := (underlyingAlgebraIso f).inv_hom_id
    rw [Category.assoc,IsMon_Hom.mul_hom f.hom.hom,MonoidalCategory.tensorHom_def,Category.assoc,
      ←comp_whiskerRight_assoc,hi,
      MonoidalCategory.id_whiskerRight,Category.id_comp]) (by
    change multiplication A ≫ f.hom.hom =
      f.hom.hom ▷ A.X ≫ A.X ◁ f.hom.hom ≫ multiplication A
    rw [←Category.assoc,←MonoidalCategory.tensorHom_def]
    exact IsMon_Hom.mul_hom f.hom.hom)

end
end MaoLuShiftTwists

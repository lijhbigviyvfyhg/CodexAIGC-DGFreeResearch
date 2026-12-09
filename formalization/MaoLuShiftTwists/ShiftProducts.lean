import MaoLuShiftTwists.GraphInverse

namespace MaoLuShiftTwists
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual
open MaoLuBimod MaoLuDerivedTensor MaoLuQuasiIsoPicard MaoLuDPicTwists MaoLuCentralBimod
noncomputable section
variable {R : Type} [CommRing R] {A B C : DGAlgebra.Algebra R}

def strictTensorRight (N : Bimod B C) : Bimod A B ⥤ Bimod A C where
  obj M := M.tensorBimod N
  map f := Bimod.whiskerRight f N
  map_id _ := Bimod.id_whiskerRight_bimod
  map_comp f g := Bimod.comp_whiskerRight_bimod f g N

variable {S : Type} [CommRing S] [Algebra R S]

def rightTwistedShift (σ : S ≃ₐ[R] S) (n : ℤ) :
    Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) :=
  InternalBimodule.restrictRightObj (constantAlgebraIso σ).hom (centralShift n)

def leftTwistedShift (σ : S ≃ₐ[R] S) (n : ℤ) :
    Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) :=
  InternalBimodule.restrictLeftObj (constantAlgebraIso σ).inv (centralShift n)

def rightShiftProductIso (σ : S ≃ₐ[R] S) (n : ℤ) :
    centralTensor (centralShift n) (graph (constantAlgebraIso σ).hom) ≅ rightTwistedShift σ n :=
  rightRestrictionTensorIso (constantAlgebraIso σ).hom (centralShift n) (Bimod.regular _) ≪≫
    (InternalBimodule.restrictRight (constantAlgebraIso σ).hom).mapIso (Bimod.rightUnitorBimod (centralShift n))

def leftShiftProductIso (σ : S ≃ₐ[R] S) (n : ℤ) :
    centralTensor (graph (constantAlgebraIso σ).hom) (centralShift n) ≅ leftTwistedShift σ n :=
  (strictTensorRight (centralShift n)).mapIso (reverseGraphAutIso (constantAlgebraIso σ)).symm ≪≫
    InternalBimodule.restrictLeftTensorIso (constantAlgebraIso σ).inv (Bimod.regular _) (centralShift n) ≪≫
      (InternalBimodule.restrictLeft (constantAlgebraIso σ).inv).mapIso (Bimod.leftUnitorBimod (centralShift n))

end
end MaoLuShiftTwists

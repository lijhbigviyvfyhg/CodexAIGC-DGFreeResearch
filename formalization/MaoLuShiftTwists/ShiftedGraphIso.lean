import MaoLuShiftTwists.TwistedScalars

namespace MaoLuShiftTwists
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuDerivedTensor MaoLuTwistFaithful MaoLuCentralBimod MaoLuDPicTwists
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def centralGraphAutReverseIso (σ : S ≃ₐ[R] S) :
    InternalBimodule.restrictLeftObj (constantAlgebraIso σ).inv
        (centralBimodule (regularModule (constantAlgebra (R := R) S))) ≅
      InternalBimodule.restrictRightObj (constantAlgebraIso σ).hom
        (centralBimodule (regularModule (constantAlgebra (R := R) S))) :=
  (InternalBimodule.restrictLeft (constantAlgebraIso σ).inv).mapIso centralRegularIso ≪≫
    reverseGraphAutIso (constantAlgebraIso σ) ≪≫
      (InternalBimodule.restrictRight (constantAlgebraIso σ).hom).mapIso centralRegularIso.symm

def centralGraphAutUnderlyingIso (σ : S ≃ₐ[R] S) :
    (constantAlgebra (R := R) S).X ≅ (constantAlgebra (R := R) S).X :=
  (Bimod.forget (constantAlgebra (R := R) S)).mapIso (centralGraphAutReverseIso σ)

theorem centralGraphAutUnderlying_left (σ : S ≃ₐ[R] S) (s : S) :
    (scalarEnd (regularModule (constantAlgebra (R := R) S)) (σ.symm s)).hom ≫
        (centralGraphAutUnderlyingIso σ).hom =
      (centralGraphAutUnderlyingIso σ).hom ≫
        (scalarEnd (regularModule (constantAlgebra (R := R) S)) s).hom := by
  let M := regularModule (constantAlgebra (R := R) S)
  let e := centralGraphAutReverseIso σ
  have h := (leftElementAction _ _ (constantElement (R := R) s)).naturality e.hom
  exact (congrArg (fun t => t ≫ (centralGraphAutUnderlyingIso σ).hom)
    (central_leftRestrict_left σ M s).symm).trans
      (h.symm.trans (congrArg (fun t => (centralGraphAutUnderlyingIso σ).hom ≫ t)
        (central_rightRestrict_left σ M s)))

theorem centralGraphAutUnderlying_right (σ : S ≃ₐ[R] S) (s : S) :
    (scalarEnd (regularModule (constantAlgebra (R := R) S)) s).hom ≫
        (centralGraphAutUnderlyingIso σ).hom =
      (centralGraphAutUnderlyingIso σ).hom ≫
        (scalarEnd (regularModule (constantAlgebra (R := R) S)) (σ s)).hom := by
  let M := regularModule (constantAlgebra (R := R) S)
  let e := centralGraphAutReverseIso σ
  have h := (rightElementAction _ _ (constantElement (R := R) s)).naturality e.hom
  exact (congrArg (fun t => t ≫ (centralGraphAutUnderlyingIso σ).hom)
    (central_leftRestrict_right σ M s).symm).trans
      (h.symm.trans (congrArg (fun t => (centralGraphAutUnderlyingIso σ).hom ≫ t)
        (central_rightRestrict_right σ M s)))

def twistedShiftUnderlyingIso (σ : S ≃ₐ[R] S) (n : ℤ) :
    (leftTwistedShift σ n).X ≅ (rightTwistedShift σ n).X :=
  (shiftFunctor (Complex R) n).mapIso (centralGraphAutUnderlyingIso σ)

def twistedShiftIso (σ : S ≃ₐ[R] S) (n : ℤ) : leftTwistedShift σ n ≅ rightTwistedShift σ n :=
  bimoduleIsoOfScalar (twistedShiftUnderlyingIso σ n) (fun s => by
    let G := shiftFunctor (Complex R) n
    let u := (centralGraphAutUnderlyingIso σ).hom
    let M := regularModule (constantAlgebra (R := R) S)
    have h : G.map (scalarEnd M (σ.symm s)).hom ≫ G.map u =
        G.map u ≫ G.map (scalarEnd M s).hom :=
      (G.map_comp _ _).symm.trans
        ((congrArg G.map (centralGraphAutUnderlying_left σ s)).trans (G.map_comp _ _))
    have hl := (central_leftRestrict_left σ (shiftedRegular n) s).trans (shifted_scalarEnd n (σ.symm s))
    have hr := (central_rightRestrict_left σ (shiftedRegular n) s).trans (shifted_scalarEnd n s)
    exact (congrArg (fun t => t ≫ G.map u) hl).trans
      (h.trans (congrArg (fun t => G.map u ≫ t) hr.symm))) (fun s => by
    let G := shiftFunctor (Complex R) n
    let u := (centralGraphAutUnderlyingIso σ).hom
    let M := regularModule (constantAlgebra (R := R) S)
    have h : G.map (scalarEnd M s).hom ≫ G.map u =
        G.map u ≫ G.map (scalarEnd M (σ s)).hom :=
      (G.map_comp _ _).symm.trans
        ((congrArg G.map (centralGraphAutUnderlying_right σ s)).trans (G.map_comp _ _))
    have hl := (central_leftRestrict_right σ (shiftedRegular n) s).trans (shifted_scalarEnd n s)
    have hr := (central_rightRestrict_right σ (shiftedRegular n) s).trans (shifted_scalarEnd n (σ s))
    exact (congrArg (fun t => t ≫ G.map u) hl).trans
      (h.trans (congrArg (fun t => G.map u ≫ t) hr.symm)))

def shiftTwistCommuteIso (σ : S ≃ₐ[R] S) (n : ℤ) :
    centralTensor (centralShift n) (MaoLuQuasiIsoPicard.graph (constantAlgebraIso σ).hom) ≅
      centralTensor (MaoLuQuasiIsoPicard.graph (constantAlgebraIso σ).hom) (centralShift n) :=
  rightShiftProductIso σ n ≪≫ (twistedShiftIso σ n).symm ≪≫ (leftShiftProductIso σ n).symm

end
end MaoLuShiftTwists

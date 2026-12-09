import MaoLuBimoduleBidual.DoubleModule
import MaoLuBimoduleBidual.CompactEvaluation
import MaoLuBimoduleBidual.Support.ModuleDGBimoduleNatTrans

namespace MaoLuBimoduleBidual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B C : DGAlgebra.Algebra R}

theorem identity_endAlgebraMap (N : LeftModule A) :
    (ModuleDGFunctorToModule.identity A).endAlgebraMap N = 𝟙 (moduleEndAlgebra N) := by
  rfl

/-- Reconstructing the full right action after the identity DG functor gives
an actual bimodule isomorphism with the original bimodule. -/
def identityBimoduleIso (P : Bimod A C) :
    (ModuleDGFunctorToModule.identity A).bimoduleObj P ≅ P :=
  Bimod.isoOfIso (Iso.refl _) (by
    change P.actLeft ≫ 𝟙 _ = (A.X ◁ 𝟙 _) ≫ P.actLeft
    rw [Category.comp_id,whiskerLeft_id,Category.id_comp]) (by
    change (moduleTensorUncurry
        ((bimoduleRightActionEndHom P ≫
          (ModuleDGFunctorToModule.identity A).endAlgebraMap (InternalBimodule.toLeftModule P)).hom)).hom ≫ 𝟙 _ =
      (𝟙 P.X ▷ C.X) ≫ P.actRight
    rw [identity_endAlgebraMap,Category.comp_id]
    change (moduleTensorUncurry (moduleTensorCurry (InternalBimodule.rightActionHom P))).hom ≫ 𝟙 _ = _
    rw [moduleTensorUncurry_curry,Category.comp_id,id_whiskerRight,Category.id_comp]
    rfl)

def identityBimoduleFunctorIso (A C : DGAlgebra.Algebra R) :
    (ModuleDGFunctorToModule.identity A).bimoduleFunctor C ≅ 𝟭 (Bimod A C) :=
  NatIso.ofComponents identityBimoduleIso (by
    intro P Q f
    apply Bimod.hom_ext
    change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom
    simp only [Category.comp_id,Category.id_comp])

def doubleBimoduleFunctor (M : Bimod A B) (C : DGAlgebra.Algebra R) :
    Bimod A C ⥤ Bimod A C := (doubleModuleDGFunctor M).bimoduleFunctor C

/-- Full homogeneous naturality constructs the additional right-C action and
the canonical unit as actual bimodule data, before any localization. -/
def canonicalBimoduleEvaluationNatTrans (M : Bimod A B) (C : DGAlgebra.Algebra R) :
    𝟭 (Bimod A C) ⟶ doubleBimoduleFunctor M C :=
  (identityBimoduleFunctorIso A C).inv ≫ (bidualModuleDGTransformation M).bimoduleNatTrans C

def canonicalBimoduleEvaluation (M : Bimod A B) (P : Bimod A C) :
    P ⟶ (doubleBimoduleFunctor M C).obj P :=
  (canonicalBimoduleEvaluationNatTrans M C).app P

theorem canonicalBimoduleEvaluation_hom (M : Bimod A B) (P : Bimod A C) :
    (canonicalBimoduleEvaluation M P).hom =
      (bidualEvaluation M (InternalBimodule.toLeftModule P)).hom := by
  change 𝟙 _ ≫ (bidualEvaluation M (InternalBimodule.toLeftModule P)).hom = _
  exact Category.id_comp _

end

noncomputable section
variable {R : Type} [CommRing R] {A B C : DGAlgebra.Algebra R}

theorem canonicalBimoduleEvaluation_quasiIso (M : Bimod A B)
    (hM : IsQuasiIso (bidualEvaluation M (regularModule A))) (P : Bimod A C)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hcompact : MaoLuCompact.IsCompact.{1,1,0}
      ((toDerived A).obj (InternalBimodule.toLeftModule P))) :
    bimoduleQuasiIsomorphisms A C (canonicalBimoduleEvaluation M P) := by
  change QuasiIso (canonicalBimoduleEvaluation M P).hom
  rw [canonicalBimoduleEvaluation_hom]
  exact strictBidualEvaluation_quasiIso_of_compact_projective M hM _ hP hcompact

def canonicalDerivedBimoduleEvaluationIso (M : Bimod A B)
    (hM : IsQuasiIso (bidualEvaluation M (regularModule A))) (P : Bimod A C)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hcompact : MaoLuCompact.IsCompact.{1,1,0}
      ((toDerived A).obj (InternalBimodule.toLeftModule P))) :
    (toDerivedBimodule A C).obj P ≅
      (toDerivedBimodule A C).obj ((doubleBimoduleFunctor M C).obj P) := by
  letI : IsIso ((toDerivedBimodule A C).map (canonicalBimoduleEvaluation M P)) :=
    Localization.inverts (toDerivedBimodule A C) (bimoduleQuasiIsomorphisms A C)
      (canonicalBimoduleEvaluation M P) (canonicalBimoduleEvaluation_quasiIso M hM P hP hcompact)
  exact asIso ((toDerivedBimodule A C).map (canonicalBimoduleEvaluation M P))

end
end MaoLuBimoduleBidual

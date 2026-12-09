import MaoLuKernelRecovery.OppositeComparison

namespace MaoLuKernelRecovery
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod
open MaoLuKoszulFunctors MaoLuKoszulEvaluation
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B C : DGAlgebra.Algebra R}

def fullFirstHomFunctor (B A C : DGAlgebra.Algebra R) (N : Bimod B C) :
    (Bimod B A)ᵒᵖ ⥤ Bimod A C where
  obj P := fullHomObject P.unop N
  map f := (bimoduleHomDGNatTrans f.unop).bimoduleApp N
  map_id P := by
    apply Bimod.hom_ext
    exact congrArg Mod_.Hom.hom (congr_app ((bimoduleHomModuleBifunctor B A).map_id P)
      (InternalBimodule.toLeftModule N))
  map_comp f g := by
    apply Bimod.hom_ext
    exact congrArg Mod_.Hom.hom (congr_app ((bimoduleHomModuleBifunctor B A).map_comp f g)
      (InternalBimodule.toLeftModule N))

theorem fullFirstHomFunctor_map_hom (N : Bimod B C) {P Q : Bimod B A} (f : P ⟶ Q) :
    ((fullFirstHomFunctor B A C N).map f.op).hom =
      moduleHomPrecomp (bimoduleLeftMap f) (InternalBimodule.toLeftModule N) :=
  bimoduleHomModuleNatTrans_hom f _

theorem fullFirstHomFunctor_map_quasiIso (N : Bimod B C)
    (hN : IsKInjective (InternalBimodule.toLeftModule N))
    {P Q : Bimod B A} (f : P ⟶ Q) (hf : bimoduleQuasiIsomorphisms B A f) :
    bimoduleQuasiIsomorphisms A C ((fullFirstHomFunctor B A C N).map f.op) := by
  change QuasiIso ((fullFirstHomFunctor B A C N).map f.op).hom
  rw [fullFirstHomFunctor_map_hom]
  exact moduleHomPrecomp_quasiIso (bimoduleLeftMap f) hf _ hN

def reverseHomStrict (P : Bimod A B) :
    (Bimod A B)ᵒᵖ ⥤ Bimod (oppositeAlgebra A) (oppositeAlgebra A) :=
  (bimoduleOppositeFunctor A B).op ⋙ fullFirstHomFunctor
    (oppositeAlgebra B) (oppositeAlgebra A) (oppositeAlgebra A)
    ((bimoduleOppositeFunctor A B).obj P)

theorem reverseHomStrict_map_quasiIso (P : Bimod A B)
    (hP : IsKInjective (rightAsLeft P)) {U V : Bimod A B}
    (f : U ⟶ V) (hf : bimoduleQuasiIsomorphisms A B f) :
    bimoduleQuasiIsomorphisms (oppositeAlgebra A) (oppositeAlgebra A)
      ((reverseHomStrict P).map f.op) :=
  fullFirstHomFunctor_map_quasiIso _ (oppositeLeft_isKInjective P hP)
    ((bimoduleOppositeFunctor A B).map f) hf

def reverseHomStrictToDerived (P : Bimod A B) :
    (Bimod A B)ᵒᵖ ⥤ DerivedBimodule (oppositeAlgebra A) (oppositeAlgebra A) :=
  reverseHomStrict P ⋙ toDerivedBimodule (oppositeAlgebra A) (oppositeAlgebra A)

theorem reverseHomStrictToDerived_inverts (P : Bimod A B)
    (hP : IsKInjective (rightAsLeft P)) :
    (bimoduleQuasiIsomorphisms A B).op.IsInvertedBy (reverseHomStrictToDerived P) := by
  intro U V f hf
  exact Localization.inverts (toDerivedBimodule (oppositeAlgebra A) (oppositeAlgebra A))
    (bimoduleQuasiIsomorphisms (oppositeAlgebra A) (oppositeAlgebra A)) _
    (reverseHomStrict_map_quasiIso P hP f.unop hf)

def reverseHomFunctor (P : Bimod A B) (hP : IsKInjective (rightAsLeft P)) :
    (DerivedBimodule A B)ᵒᵖ ⥤ DerivedBimodule (oppositeAlgebra A) (oppositeAlgebra A) :=
  Localization.lift (reverseHomStrictToDerived P) (reverseHomStrictToDerived_inverts P hP)
    (toDerivedBimodule A B).op

def reverseHomFunctorFactors (P : Bimod A B) (hP : IsKInjective (rightAsLeft P)) :
    (toDerivedBimodule A B).op ⋙ reverseHomFunctor P hP ≅ reverseHomStrictToDerived P :=
  Localization.fac (reverseHomStrictToDerived P) (reverseHomStrictToDerived_inverts P hP)
    (toDerivedBimodule A B).op

def fullOppositeBidualEvaluation (P : Bimod A B) (T : Bimod A A) :
    (bimoduleOppositeFunctor A A).obj T ⟶
      (reverseHomStrict P).obj (Opposite.op (fullHomObject T P)) :=
  nativeBimoduleTensorHomUnitApp
    ((bimoduleOppositeFunctor A B).obj (fullHomObject T P))
    ((bimoduleOppositeFunctor A A).obj T) ≫
  (bimoduleHomDGFunctor ((bimoduleOppositeFunctor A B).obj (fullHomObject T P))).bimoduleMap
    ((bimoduleOppositeTensorIso T (fullHomObject T P)).hom ≫
      (bimoduleOppositeFunctor A B).map (fullHomEvaluation T P))

theorem fullOppositeBidualEvaluation_transpose (P : Bimod A B) (T : Bimod A A) :
    fullOppositeBidualEvaluation P T =
      (nativeBimoduleTensorHomAdjunction
        ((bimoduleOppositeFunctor A B).obj (fullHomObject T P)) (oppositeAlgebra A)).homEquiv _ _
        ((bimoduleOppositeTensorIso T (fullHomObject T P)).hom ≫
          (bimoduleOppositeFunctor A B).map (fullHomEvaluation T P)) := rfl

end
end MaoLuKernelRecovery

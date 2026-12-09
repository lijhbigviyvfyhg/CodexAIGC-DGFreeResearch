import MaoLuKernelRecovery.HomActionComparison

set_option maxHeartbeats 1000000

namespace MaoLuKernelRecovery
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulEvaluation
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem firstHomOppositeLeftIso_inv (T : Bimod A A) (P : Bimod A B) :
    (firstHomOppositeLeftIso T P).inv.hom = 𝟙 _ := by
  have h := congrArg Mod_.Hom.hom (firstHomOppositeLeftIso T P).inv_hom_id
  simpa only [Mod_.comp_hom', firstHomOppositeLeftIso_hom, Category.comp_id,
    Mod_.id_hom'] using h

def oppositeBidualComplexIso (P : Bimod A B) (T : Bimod A A) :
    ((reverseHomStrict P).obj (Opposite.op (fullHomObject T P))).X ≅
      (strictDoubleHomModule P (InternalBimodule.toLeftModule T)).X :=
  ((moduleHomFunctor (oppositeAlgebra B)).mapIso
    (firstHomOppositeLeftIso T P).symm.op).app
      (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor A B).obj P)) ≪≫
  (moduleHomCovariant (homOpGradedAction P (InternalBimodule.toLeftModule T)).toModule).mapIso
    (oppositeLeftIso P)

theorem oppositeBidualComplexIso_hom_val (P : Bimod A B) (T : Bimod A A)
    (r : ℤ) (z : (((reverseHomStrict P).obj (Opposite.op (fullHomObject T P))).X.X r)) :
    ((oppositeBidualComplexIso P T).hom.f r z).val = z.val := by
  change ((Cochain.ofHom (firstHomOppositeLeftIso T P).inv.hom).comp z.val (zero_add r)).comp
    (Cochain.ofHom (oppositeLeftIso P).hom.hom) (add_zero r) = z.val
  rw [firstHomOppositeLeftIso_inv, oppositeLeftIso_hom, Cochain.id_comp]
  exact Cochain.comp_id z.val

theorem nativeFullHomMap_hom {C D E : DGAlgebra.Algebra R} (U : Bimod C D)
    {M N : Bimod C E} (f : M ⟶ N) :
    ((bimoduleHomDGFunctor U).bimoduleMap f).hom =
      moduleHomPostcomp (InternalBimodule.toLeftModule U) (bimoduleLeftMap f) :=
  (congrArg Mod_.Hom.hom (nativeBimoduleHom_leftMap U f)).trans
    (bimoduleHomModuleFunctor_map_hom U (bimoduleLeftMap f))

theorem fullOppositeBidualEvaluation_hom (P : Bimod A B) (T : Bimod A A) :
    (fullOppositeBidualEvaluation P T).hom =
      ((bimoduleTensorHomAdjunction
        ((bimoduleOppositeFunctor A B).obj (fullHomObject T P))).unit.app
          (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor A A).obj T))).hom ≫
      moduleHomPostcomp
        (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor A B).obj (fullHomObject T P)))
        (bimoduleLeftMap (B := oppositeAlgebra B) (A := oppositeAlgebra A)
          ((bimoduleOppositeTensorIso T (fullHomObject T P)).hom ≫
          (bimoduleOppositeFunctor A B).map (fullHomEvaluation T P))) := by
  change (nativeBimoduleTensorHomUnitApp
    ((bimoduleOppositeFunctor A B).obj (fullHomObject T P))
    ((bimoduleOppositeFunctor A A).obj T)).hom ≫ _ = _
  rw [nativeFullHomMap_hom]
  rfl

end
end MaoLuKernelRecovery

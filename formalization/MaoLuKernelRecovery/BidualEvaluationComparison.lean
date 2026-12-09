import MaoLuKernelRecovery.BidualComplexComparison

set_option maxHeartbeats 1000000

namespace MaoLuKernelRecovery
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulEvaluation
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem fullOppositeBidualEvaluation_value (P : Bimod A B) (T : Bimod A A)
    (r : ℤ) (x : T.X.X r) (j q : ℤ) (h : j+r=q)
    (z : aLinearCochains (InternalBimodule.toLeftModule T) (InternalBimodule.toLeftModule P) j) :
    (((fullOppositeBidualEvaluation P T).hom.f r x).val.v j q h z) =
      (r*j).negOnePow • z.val.v r q (by omega) x := by
  let f := (bimoduleOppositeTensorIso T (fullHomObject T P)).hom ≫
    (bimoduleOppositeFunctor A B).map (fullHomEvaluation T P)
  let η := (bimoduleTensorHomAdjunction
    ((bimoduleOppositeFunctor A B).obj (fullHomObject T P))).unit.app
      (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor A A).obj T))
  rw [fullOppositeBidualEvaluation_hom]
  change (((η.hom.f r x).val.comp (Cochain.ofHom f.hom) (add_zero r)).v j q h) z = _
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  change f.hom.f q ((η.hom.f r x).val.v j q h z) = _
  dsimp only [η]
  rw [bimoduleTensorHomAdjunction_unit_v, module_map_units]
  change (r*j).negOnePow •
    ((bimoduleTensorπ ((bimoduleOppositeFunctor A B).obj (fullHomObject T P))
        (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor A A).obj T)) ≫
      bimoduleOppositeTensorHom T (fullHomObject T P)) ≫ (fullHomEvaluation T P).hom).f q
        (tmul _ _ j r q h z x) = _
  rw [bimoduleOppositeTensorHom_π]
  change (r*j).negOnePow • (fullHomEvaluation T P).hom.f q
    ((bimoduleTensorπ T (InternalBimodule.toLeftModule (fullHomObject T P))).f q
      ((braidMap (fullHomObject T P).X T.X).f q (tmul _ _ j r q h z x))) = _
  rw [braidMap_tmul, module_map_units, module_map_units]
  change (r*j).negOnePow • ((j*r).negOnePow •
    ((bimoduleTensorHomAdjunction T).counit.app (InternalBimodule.toLeftModule P)).hom.f q
      ((bimoduleTensorπ T ((bimoduleHomModuleFunctor T).obj (InternalBimodule.toLeftModule P))).f q
        (tmul T.X _ r j q (by omega) x z))) = _
  have he := bimoduleTensorHomAdjunction_counit_apply_π T
    (InternalBimodule.toLeftModule P) r j q (by omega) x z
  have hs : ((r*j).negOnePow * (j*r).negOnePow) * (r*j).negOnePow = (r*j).negOnePow := by
    rw [mul_comm j r, Int.units_mul_self, one_mul]
  calc
    _ = (r*j).negOnePow • ((j*r).negOnePow • ((r*j).negOnePow • z.val.v r q (by omega) x)) :=
      congrArg (fun v : P.X.X q => (r*j).negOnePow • ((j*r).negOnePow • v)) he
    _ = _ := by rw [smul_smul, smul_smul, hs]

theorem fullOppositeBidualEvaluation_comparison (P : Bimod A B) (T : Bimod A A) :
    (fullOppositeBidualEvaluation P T).hom ≫ (oppositeBidualComplexIso P T).hom =
      (bidualEvaluation P (InternalBimodule.toLeftModule T)).hom := by
  apply HomologicalComplex.Hom.ext
  funext r
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((oppositeBidualComplexIso P T).hom.f r ((fullOppositeBidualEvaluation P T).hom.f r x)).val = _
  rw [oppositeBidualComplexIso_hom_val]
  apply Cochain.ext
  intro j q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact fullOppositeBidualEvaluation_value P T r x j q h z

end

noncomputable section
variable {R : Type} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem fullOppositeBidualEvaluation_quasiIso (P : Bimod A B)
    (hP : IsQuasiIso (bidualEvaluation P (regularModule A))) (T : Bimod A A)
    (hT : IsKProjective (InternalBimodule.toLeftModule T))
    (hc : MaoLuCompact.IsCompact.{1,1,0} ((toDerived A).obj (InternalBimodule.toLeftModule T))) :
    bimoduleQuasiIsomorphisms (oppositeAlgebra A) (oppositeAlgebra A)
      (fullOppositeBidualEvaluation P T) := by
  have h := MaoLuBimoduleBidual.strictBidualEvaluation_quasiIso_of_compact_projective P hP
    (InternalBimodule.toLeftModule T) hT hc
  change QuasiIso (bidualEvaluation P (InternalBimodule.toLeftModule T)).hom at h
  change QuasiIso (fullOppositeBidualEvaluation P T).hom
  rw [← fullOppositeBidualEvaluation_comparison P T] at h
  exact (quasiIso_iff_comp_right _ _).1 h

end
end MaoLuKernelRecovery

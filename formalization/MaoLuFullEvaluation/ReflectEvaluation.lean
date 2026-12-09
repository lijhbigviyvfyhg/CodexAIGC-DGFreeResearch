import MaoLuFullEvaluation.StrictEvaluation

namespace MaoLuFullEvaluation
open CategoryTheory DGAlgebra MaoLuKoszulEvaluation MaoLuKoszulRestricted MaoLuKoszulPerfect
noncomputable section
variable {R : Type} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem Hom_reflects_quasiIso_on_cells (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (MaoLuKoszulGenerators.rightActionUnit P))
    {M N : LeftModule B} (f : M ⟶ N)
    (hM : retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P)) ((toDerived B).obj M))
    (hN : retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P)) ((toDerived B).obj N))
    (hHom : IsQuasiIso ((bimoduleHomModuleFunctor P).map f)) : IsQuasiIso f := by
  let S := retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P))
  let E := compactMoritaEquivalence P hP hformality
  let X : S.FullSubcategory := ⟨(toDerived B).obj M,hM⟩
  let Y : S.FullSubcategory := ⟨(toDerived B).obj N,hN⟩
  let g : X ⟶ Y := (toDerived B).map f
  have hmap : IsIso ((moduleHomFunctor P).map ((toDerived B).map f)) :=
    (NatIso.isIso_map_iff (moduleHomProjectiveFactors P hP) f).2
      ((toDerived_map_isIso_iff A _).2 hHom)
  letI : IsIso ((perfectObjects A).ι.map (E.inverse.map g)) := hmap
  letI : IsIso (E.inverse.map g) := isIso_of_reflects_iso _ (perfectObjects A).ι
  letI : IsIso g := isIso_of_reflects_iso g E.inverse
  haveI : IsIso ((toDerived B).map f) := inferInstanceAs (IsIso (S.ι.map g))
  exact (toDerived_map_isIso_iff B f).1 inferInstance

theorem Hom_object_compact_on_cells (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (MaoLuKoszulGenerators.rightActionUnit P))
    (N : LeftModule B)
    (hN : retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P)) ((toDerived B).obj N)) :
    MaoLuCompact.IsCompact.{1,1,0} ((toDerived A).obj ((bimoduleHomModuleFunctor P).obj N)) :=
  (MaoLuFiniteCells.compactProperty (C := Derived A)).prop_of_iso
    ((moduleHomProjectiveFactors P hP).app N)
    (moduleHom_cells_image_compact P hP hformality _ hN)

theorem projective_evaluation_quasiIso (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (MaoLuKoszulGenerators.rightActionUnit P))
    {Q : LeftModule A} {N : LeftModule B}
    (q : Q ⟶ (bimoduleHomModuleFunctor P).obj N) (hq : IsQuasiIso q)
    (hQ : IsKProjective Q)
    (hN : retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P)) ((toDerived B).obj N)) :
    IsQuasiIso (moduleResolvedEvaluation P q) := by
  letI : IsIso ((toDerived A).map q) := (toDerived_map_isIso_iff A q).2 hq
  have hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived A).obj Q) :=
    (MaoLuFiniteCells.compactProperty (C := Derived A)).prop_of_iso (asIso ((toDerived A).map q)).symm
      (Hom_object_compact_on_cells P hP hformality N hN)
  have hsource : retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P))
      ((toDerived B).obj ((bimoduleTensorModuleFunctor P).obj Q)) :=
    (retractCells _).prop_of_iso (moduleTensorProjectiveIso P Q hQ)
      (moduleTensor_compact_image P _ hcompact)
  exact Hom_reflects_quasiIso_on_cells P hP hformality _ hsource hN
    (Hom_evaluation_quasiIso P q hq (strictUnit_quasiIso_of_compact_projective P hP hformality Q hQ hcompact))

end
end MaoLuFullEvaluation

import MaoLuExactModels.CompactStage
import MaoLuExactModels.ResolutionCofan

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits DGAlgebra
noncomputable section
variable {R : Type} [CommRing R] (A : DGAlgebra.Algebra R)

theorem compact_derived_resolution_stage_retract (N : LeftModule A)
    (hN : MaoLuCompact.IsCompact.{1,1,0} ((toDerived A).obj N)) :
    ∃ n, ∃ j : (toDerived A).obj N⟶(toDerived A).obj (moduleResolutionStage N n).source,
      j≫(toDerived A).map (moduleResolutionStage N n).augmentation=𝟙 ((toDerived A).obj N) := by
  let Q := toDerived A
  let P := moduleResolutionSequence N
  let c := derivedSequenceCofan A P
  let d := moduleResolutionSequenceDifferential N
  let a := moduleResolutionTransition N
  have hd (n : ℕ) : c.inj n≫Q.map d=c.inj n-Q.map (a n)≫c.inj (n+1) := by
    change Q.map (moduleSequenceι P n)≫Q.map d=Q.map (moduleSequenceι P n)-Q.map (a n)≫Q.map (moduleSequenceι P (n+1))
    rw [←Q.map_comp,resolutionDifference_inj,Q.map_sub,Q.map_comp]
  let u := moduleResolutionTelescopeMap N
  letI : IsIso (Q.map u) := Localization.inverts Q (quasiIsomorphisms A) u (moduleResolutionTelescopeMap_quasiIso N)
  obtain ⟨n,j,hj⟩ := compact_telescope_stage_factor (fun n => Q.obj (P n)) c
    (derivedSequenceCofanIsColimit A P) (fun n => Q.map (a n)) (Q.map d) hd
    (Q.map (moduleConeInr d)) (strictDerivedStandardTriangle A d).mor₃
    (strictDerivedStandardTriangle_distinguished A d) hN (inv (Q.map u))
  refine ⟨n,j,?_⟩
  have hcomp : Q.map (moduleSequenceι P n)≫Q.map (moduleConeInr d)≫Q.map u=
      Q.map (moduleResolutionStage N n).augmentation := by
    rw [←Q.map_comp,←Q.map_comp]
    apply Q.congr_map
    simpa only [moduleTelescopeι,Category.assoc] using
      moduleTelescopeι_map P a (fun n => (moduleResolutionStage N n).augmentation) (moduleResolutionTransition_comp N) n
  have h := congrArg (fun z => z≫Q.map u) hj
  dsimp only at h
  change inv (Q.map u)≫Q.map u=(j≫Q.map (moduleSequenceι P n)≫Q.map (moduleConeInr d))≫Q.map u at h
  rw [Category.assoc,Category.assoc,hcomp,IsIso.inv_hom_id] at h
  exact h.symm

theorem every_compact_derived_resolution_stage_retract (X : Derived A)
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    ∃ N : LeftModule A, ∃ n, ∃ j : X⟶(toDerived A).obj (moduleResolutionStage N n).source,
      ∃ r : (toDerived A).obj (moduleResolutionStage N n).source⟶X, j≫r=𝟙 X := by
  let Q := toDerived A
  letI : Q.EssSurj := Localization.essSurj Q (quasiIsomorphisms A)
  let N := Q.objPreimage X
  let e := Q.objObjPreimageIso X
  have hN : MaoLuCompact.IsCompact.{1,1,0} (Q.obj N) := MaoLuCompact.isCompact_of_iso e.symm hX
  obtain ⟨n,j,hj⟩ := compact_derived_resolution_stage_retract A N hN
  refine ⟨N,n,e.inv≫j,Q.map (moduleResolutionStage N n).augmentation≫e.hom,?_⟩
  rw [Category.assoc,←Category.assoc j,hj,Category.id_comp,Iso.inv_hom_id]

end
end MaoLuExactModels

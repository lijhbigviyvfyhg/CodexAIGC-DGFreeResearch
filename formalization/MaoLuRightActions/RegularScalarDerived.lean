import MaoLuRightActions.RegularScalarStalk

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuExactModels
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance regularScalarDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem regularScalarDerived_intertwines (s : S) :
    (ordinaryDerivedEquivalence (R := R) (S := S)).functor.map
      ((derivedScalarRingHom (regularModule (constantAlgebra (R := R) S))) s)≫
        (regularDerivedOrdinaryIso (R := R) (S := S)).hom=
      (regularDerivedOrdinaryIso (R := R) (S := S)).hom≫
        (DerivedCategory.singleFunctor (ModuleCat S) 0).map (moduleRegularEndEquiv S s) := by
  let A := constantAlgebra (R := R) S
  let N := regularModule A
  let f := MaoLuCentralBimod.scalarEnd N s
  let E := ordinaryDerivedEquivalence (R := R) (S := S)
  let Q := toDerived A
  let DQ := DerivedCategory.Q (C := ModuleCat S)
  let ε := ordinaryDerivedEquivalenceFactors (R := R) (S := S)
  let e := regularOrdinaryStalkIso (R := R) (S := S)
  have hn : E.functor.map (Q.map f)≫ε.hom.app N=ε.hom.app N≫DQ.map (ordinaryMap f) := ε.hom.naturality f
  change E.functor.map (Q.map f)≫(ε.hom.app N≫DQ.map e.hom)=
    (ε.hom.app N≫DQ.map e.hom)≫DQ.map ((single (ModuleCat S) (ComplexShape.up ℤ) 0).map (moduleRegularEndEquiv S s))
  calc
    _ = (E.functor.map (Q.map f)≫ε.hom.app N)≫DQ.map e.hom := (Category.assoc _ _ _).symm
    _ = (ε.hom.app N≫DQ.map (ordinaryMap f))≫DQ.map e.hom := by rw [hn]
    _ = ε.hom.app N≫DQ.map (ordinaryMap f≫e.hom) := by rw [Category.assoc,←DQ.map_comp]
    _ = ε.hom.app N≫DQ.map (e.hom≫(single (ModuleCat S) (ComplexShape.up ℤ) 0).map (moduleRegularEndEquiv S s)) := by
      rw [regularScalarStalk_intertwines]
    _ = _ := by rw [DQ.map_comp,Category.assoc]

theorem derivedScalarRingHom_regular_bijective : Function.Bijective
    (derivedScalarRingHom (regularModule (constantAlgebra (R := R) S))) := by
  let A := constantAlgebra (R := R) S
  let X := (toDerived A).obj (regularModule A)
  let E := ordinaryDerivedEquivalence (R := R) (S := S)
  let e := regularDerivedOrdinaryIso (R := R) (S := S)
  let J := (functorEndRingEquiv E.functor X).trans (isoEndRingEquiv e)
  let ρ := derivedScalarRingHom (regularModule A)
  let T := singleRegularEndEquiv S 0
  have hJ (s : S) : J (ρ s)=T s := by
    change e.inv≫E.functor.map (ρ s)≫e.hom=T s
    have hs : E.functor.map (ρ s)≫e.hom=e.hom≫T s := regularScalarDerived_intertwines s
    rw [hs,←Category.assoc,Iso.inv_hom_id,Category.id_comp]
  have hρ : (fun s => ρ s)=(fun s => J.symm (T s)) := by
    funext s
    apply J.injective
    rw [J.apply_symm_apply,hJ]
  change Function.Bijective (fun s => ρ s)
  rw [hρ]
  exact J.symm.bijective.comp T.bijective

end
end MaoLuRightActions

import MaoLuFiniteCells.CompactFactorProperty
import MaoLuFiniteCells.ExactProperty
import MaoLuTensorSupport.ModuleProjectiveGeneration
import MaoLuTiltingAction.RegularCompact

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DGAlgebra
noncomputable section
variable {R : Type} [CommRing R] (A : DGAlgebra.Algebra R)

theorem homotopyDerived_compactFactor (X : HomotopyDerived A) :
    CompactFactor.{1,1,0} (FiniteCell ((strictToHomotopyDerived A).obj (regularModule A))) X := by
  let G := (strictToHomotopyDerived A).obj (regularModule A)
  let P := FiniteCell G
  let Q := CompactFactor.{1,1,0} P
  letI : Q.IsTriangulated := compactFactorProperty_triangulated P
    (fun Z hZ => finiteCell_compact (MaoLuTiltingAction.regularHomotopyDerived_compact A) hZ)
  let F := homotopyToDerived A
  let T := Q.inverseImage F
  letI : T.IsTriangulated := exactInverseImage_triangulated F Q
  have hcoprod (I : Type) (M : I→LeftModule A)
      (hM : ∀ i, T ((toModuleHomotopy A).obj (M i))) :
      T ((toModuleHomotopy A).obj (moduleCoproduct M)) := by
    exact compactFactor_cofan_closed P
      (fun i => (strictToHomotopyDerived A).obj (M i))
      (Cofan.mk ((strictToHomotopyDerived A).obj (moduleCoproduct M))
        (fun i => (strictToHomotopyDerived A).map (moduleCoproductι M i)))
      (strictDerivedModuleCoproductIsColimit A M) hM
  have hreg : T ((toModuleHomotopy A).obj (regularModule A)) := by
    intro Z _ f
    exact ⟨G,finiteCell_generator G,f,𝟙 G,Category.comp_id f⟩
  let L := strictToHomotopyDerived A
  letI : L.EssSurj := Localization.essSurj L (quasiIsomorphisms A)
  let N := L.objPreimage X
  have hres : Q (L.obj (moduleResolutionTelescope N)) :=
    ModuleProjectiveGeneration.resolutionTelescope T hcoprod hreg N
  letI : IsIso (L.map (moduleResolutionTelescopeMap N)) :=
    (strictToHomotopyDerived_map_isIso_iff A _).2 (moduleResolutionTelescopeMap_quasiIso N)
  exact Q.prop_of_iso (asIso (L.map (moduleResolutionTelescopeMap N))≪≫L.objObjPreimageIso X) hres

theorem homotopyDerived_compact_finiteCell_retract (X : HomotopyDerived A)
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    ∃ Z : HomotopyDerived A, FiniteCell ((strictToHomotopyDerived A).obj (regularModule A)) Z ∧
      ∃ j : X⟶Z, ∃ r : Z⟶X, j≫r=𝟙 X :=
  homotopyDerived_compactFactor A X X hX (𝟙 X)

theorem every_compact_DG_finiteCell_retract (X : Derived A)
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    ∃ Z : Derived A, FiniteCell ((toDerived A).obj (regularModule A)) Z ∧
      ∃ j : X⟶Z, ∃ r : Z⟶X, j≫r=𝟙 X := by
  let E := derivedEquivalence A
  have hEX := MaoLuTiltingAction.compact_map_equivalence E hX
  obtain ⟨Z,hZ,j,r,hjr⟩ := homotopyDerived_compact_finiteCell_retract A (E.functor.obj X) hEX
  have hEZ := finiteCell_map E.inverse hZ
  have hZ' := finiteCell_change_generator ((derivedEquivalenceInverseFactors A).app (regularModule A)) hEZ
  refine ⟨E.inverse.obj Z,hZ',(E.unitIso.app X).hom≫E.inverse.map j,
    E.inverse.map r≫(E.unitIso.app X).inv,?_⟩
  simp only [Category.assoc,←E.inverse.map_comp_assoc,hjr,E.inverse.map_id,
    Category.id_comp,Iso.hom_inv_id]

end
end MaoLuFiniteCells

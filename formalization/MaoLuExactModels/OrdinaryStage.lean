import MaoLuExactModels.CompactResolutionStage
import MaoLuExactModels.OrdinaryDerivedConditions

namespace MaoLuExactModels
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance ordinaryStageDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem every_compact_ordinary_resolution_stage_retract (Y : DerivedCategory (ModuleCat S))
    (hY : MaoLuCompact.IsCompact.{1,1,0} Y) :
    ∃ N : LeftModule (constantAlgebra (R := R) S), ∃ n,
      ∃ j : Y⟶(DerivedCategory.Q (C := ModuleCat S)).obj (ordinaryComplex (moduleResolutionStage N n).source),
      ∃ r : (DerivedCategory.Q (C := ModuleCat S)).obj (ordinaryComplex (moduleResolutionStage N n).source)⟶Y,
        j≫r=𝟙 Y := by
  let A := constantAlgebra (R := R) S
  let E : Derived A≌DerivedCategory (ModuleCat S) := ordinaryDerivedEquivalence
  letI : E.symm.functor.Additive := ordinaryDerivedInverse_additive (R := R) (S := S)
  have hX : MaoLuCompact.IsCompact.{1,1,0} (E.inverse.obj Y) :=
    MaoLuTiltingAction.compact_map_equivalence E.symm hY
  obtain ⟨N,n,j,r,hjr⟩ := every_compact_derived_resolution_stage_retract A _ hX
  let e := ordinaryDerivedEquivalenceFactors (R := R) (S := S) |>.app (moduleResolutionStage N n).source
  refine ⟨N,n,(E.counitIso.app Y).inv≫E.functor.map j≫e.hom,
    e.inv≫E.functor.map r≫(E.counitIso.app Y).hom,?_⟩
  simp only [Category.assoc,Iso.hom_inv_id_assoc,←E.functor.map_comp_assoc,hjr,E.functor.map_id,
    Category.id_comp,Iso.inv_hom_id]

end
end MaoLuExactModels

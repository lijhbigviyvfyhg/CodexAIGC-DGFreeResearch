import MaoLuFiniteCells.OrdinaryExactFunctor
import MaoLuFiniteCells.FiniteFreeDerivedCones
import MaoLuExactModels.RegularOrdinary

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex Module DGAlgebra
open MaoLuKoszulDual MaoLuConstantModules MaoLuExactModels
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] [Algebra R S]
local instance ordinaryFiniteRetractCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem exactOrdinary_regular_finite : HasFiniteFreeModel
    ((exactOrdinaryFunctor (R := R) (S := S)).obj
      ((toDerived (constantAlgebra (R := R) S)).obj (regularModule (constantAlgebra S)))) := by
  let e := (exactOrdinaryFactors (R := R) (S := S)).app (regularModule (constantAlgebra S))≪≫
    (DerivedCategory.Q (C := ModuleCat S)).mapIso regularOrdinaryStalkIso
  exact HasFiniteFreeModel.prop_of_iso e.symm (hasFiniteFreeModel_single 0)

include R in
theorem every_compact_ordinary_finiteFree_retract (X : DerivedCategory (ModuleCat.{0} S))
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    ∃ (K : CochainComplex (ModuleCat.{0} S) ℤ) (r : ℤ→ℕ)
      (_ : ∀ i : ℤ, Basis (Fin (r i)) S (K.X i)), Set.Finite (Function.support r) ∧
        ∃ j : X⟶(DerivedCategory.Q (C := ModuleCat S)).obj K,
        ∃ z : (DerivedCategory.Q (C := ModuleCat S)).obj K⟶X, j≫z=𝟙 X := by
  let E := ordinaryDerivedEquivalence (R := R) (S := S)
  let F := exactOrdinaryFunctor (R := R) (S := S)
  letI : E.symm.functor.Additive := ordinaryDerivedInverse_additive (R := R) (S := S)
  have hY := MaoLuTiltingAction.compact_map_equivalence E.symm hX
  obtain ⟨Z,hZ,j,z,hjz⟩ := every_compact_DG_finiteCell_retract
    (constantAlgebra (R := R) S) (E.inverse.obj X) hY
  have hFZ := finiteCell_hasFiniteFreeModel (exactOrdinary_regular_finite (R := R) (S := S))
    (finiteCell_map F hZ)
  obtain ⟨K,⟨r,⟨b⟩,hr⟩,⟨eK⟩⟩ := hFZ
  let eX : F.obj (E.inverse.obj X)≅X := (exactOrdinaryComparison.app (E.inverse.obj X))≪≫E.counitIso.app X
  refine ⟨K,r,b,hr,eX.inv≫F.map j≫eK.inv,eK.hom≫F.map z≫eX.hom,?_⟩
  simp only [Category.assoc,Iso.inv_hom_id_assoc,←F.map_comp_assoc,hjz,F.map_id,
    Category.id_comp,Iso.inv_hom_id]

end
end MaoLuFiniteCells

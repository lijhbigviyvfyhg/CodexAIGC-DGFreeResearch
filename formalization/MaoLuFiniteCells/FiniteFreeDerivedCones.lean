import MaoLuFiniteCells.FiniteFreeDerivedModels
import MaoLuFiniteCells.FiniteCellProperty

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex Module
noncomputable section
variable {S : Type} [CommRing S] [Nontrivial S]
local instance finiteFreeDerivedConesCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem hasFiniteFreeModel_triangle_third (T : Triangle (DerivedCategory (ModuleCat.{0} S)))
    (hT : T∈distTriang (DerivedCategory (ModuleCat S)))
    (hA : HasFiniteFreeModel T.obj₁) (hB : HasFiniteFreeModel T.obj₂) : HasFiniteFreeModel T.obj₃ := by
  obtain ⟨K,hK,⟨eK⟩⟩ := hA
  obtain ⟨L,hL,⟨eL⟩⟩ := hB
  let Q := DerivedCategory.Q (C := ModuleCat S)
  let a := eK.hom≫T.mor₁≫eL.inv
  obtain ⟨f,hf⟩ := finiteFree_DQ_map_surjective hK L a
  let U := Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)
  have hU : U∈distTriang (DerivedCategory (ModuleCat S)) := ordinaryDerived_cone_distinguished f
  have hw : U.mor₁≫eL.hom=eK.hom≫T.mor₁ := by
    change Q.map f≫eL.hom=_
    rw [hf]
    simp only [a,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  let e := isoTriangleOfIso₁₂ U T hU hT eK eL hw
  exact ⟨CochainComplex.mappingCone f,finiteFreeComplex_cone hK hL f,⟨Triangle.π₃.mapIso e⟩⟩

theorem hasFiniteFreeModel_triangle_middle (T : Triangle (DerivedCategory (ModuleCat.{0} S)))
    (hT : T∈distTriang (DerivedCategory (ModuleCat S)))
    (hA : HasFiniteFreeModel T.obj₁) (hC : HasFiniteFreeModel T.obj₃) : HasFiniteFreeModel T.obj₂ :=
  hasFiniteFreeModel_triangle_third T.invRotate (inv_rot_of_distTriang T hT)
    (hasFiniteFreeModel_shift hC (-1 : ℤ)) hA

instance hasFiniteFreeModel_triangulated : (HasFiniteFreeModel (S := S)).IsTriangulated where
  ext₂' T hT hA hC := HasFiniteFreeModel.le_isoClosure _ (hasFiniteFreeModel_triangle_middle T hT hA hC)

theorem finiteCell_hasFiniteFreeModel {G X : DerivedCategory (ModuleCat.{0} S)}
    (hG : HasFiniteFreeModel G) (hX : FiniteCell G X) : HasFiniteFreeModel X :=
  hX HasFiniteFreeModel inferInstance inferInstance hG

end
end MaoLuFiniteCells

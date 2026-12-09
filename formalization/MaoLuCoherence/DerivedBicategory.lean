import MaoLuCoherence.PentagonTriangle

namespace MaoLuCoherence
open CategoryTheory DGAlgebra
open MaoLuDerivedPairs
noncomputable section
universe u

/-- A separate object type keeps the ordinary category of DG algebra homomorphisms intact. -/
structure BimoduleAlgebra (k : Type u) [Field k] where
  algebra : DGAlgebra.Algebra k

variable {k : Type u} [Field k]

def derivedBicategory : Bicategory (BimoduleAlgebra k) where
  Hom A B := FlatDerivedBimodule (A.algebra,B.algebra)
  homCategory A B := flatDerivedCategory (A.algebra,B.algebra)
  id A := (toFlatDerived (A.algebra,A.algebra)).obj (flatUnit A.algebra)
  comp {A B C} M N := ((explicitCurriedTensor A.algebra B.algebra C.algebra).obj M).obj N
  whiskerLeft {A B C} M _ _ f := ((explicitCurriedTensor A.algebra B.algebra C.algebra).obj M).map f
  whiskerRight {A B C} {_ _} f N := ((explicitCurriedTensor A.algebra B.algebra C.algebra).map f).app N
  associator := tensorAssociator
  leftUnitor {A B} M := (explicitLeftUnitorNatIso A.algebra B.algebra).app M
  rightUnitor {A B} M := (explicitRightUnitorNatIso A.algebra B.algebra).app M
  whiskerLeft_id M N := CategoryTheory.Functor.map_id _ _
  whiskerLeft_comp {A B C} M {_ _ _} f g := CategoryTheory.Functor.map_comp _ _ _
  id_whiskerLeft {A B} {M N} f := by
    apply (cancel_mono ((explicitLeftUnitorNatIso A.algebra B.algebra).hom.app N)).1
    simp only [Category.assoc,Iso.app_hom,Iso.app_inv,Iso.inv_hom_id_app,Category.comp_id]
    simpa only [CategoryTheory.Functor.id_obj,CategoryTheory.Functor.id_map,Category.comp_id]
      using (explicitLeftUnitorNatIso A.algebra B.algebra).hom.naturality f
  comp_whiskerLeft {A B C D} M N {P P'} f := by
    apply (cancel_mono (tensorAssociator M N P').hom).1
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact (((explicitAssociatorNatIso A.algebra B.algebra C.algebra D.algebra).hom.app M).app N).naturality f
  id_whiskerRight {A B C} M N := by
    exact NatTrans.congr_app ((explicitCurriedTensor A.algebra B.algebra C.algebra).map_id M) N
  comp_whiskerRight {A B C} {M N P} f g Q := by
    exact NatTrans.congr_app ((explicitCurriedTensor A.algebra B.algebra C.algebra).map_comp f g) Q
  whiskerRight_id {A B} {M N} f := by
    apply (cancel_mono ((explicitRightUnitorNatIso A.algebra B.algebra).hom.app N)).1
    simp only [Category.assoc,Iso.app_hom,Iso.app_inv,Iso.inv_hom_id_app,Category.comp_id]
    simpa only [CategoryTheory.Functor.id_obj,CategoryTheory.Functor.id_map,Category.comp_id]
      using (explicitRightUnitorNatIso A.algebra B.algebra).hom.naturality f
  whiskerRight_comp {A B C D} {M M'} f N P := by
    apply (cancel_epi (tensorAssociator M N P).hom).1
    simp only [←Category.assoc,Iso.hom_inv_id,Category.id_comp]
    exact (NatTrans.congr_app
      (NatTrans.congr_app ((explicitAssociatorNatIso A.algebra B.algebra C.algebra D.algebra).hom.naturality f) N) P).symm
  whisker_assoc {A B C D} M {N N'} f P := by
    apply (cancel_mono (tensorAssociator M N' P).hom).1
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact NatTrans.congr_app
      (((explicitAssociatorNatIso A.algebra B.algebra C.algebra D.algebra).hom.app M).naturality f) P
  whisker_exchange {A B C} {M M'} {N N'} f g := by
    exact ((explicitCurriedTensor A.algebra B.algebra C.algebra).map f).naturality g
  pentagon {A B C D E} M N P Q := tensorPentagon A.algebra B.algebra C.algebra D.algebra E.algebra M N P Q
  triangle {A B C} M N := tensorTriangle A.algebra B.algebra C.algebra M N

end
end MaoLuCoherence

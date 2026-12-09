import MaoLuCoherence.LocalizedCoherence

namespace MaoLuCoherence
open CategoryTheory DGAlgebra
open MaoLuDerivedPairs
noncomputable section
universe u
variable {k : Type u} [Field k]

def tensorAssociator {A B C D : DGAlgebra.Algebra k}
    (M : FlatDerivedBimodule (A,B)) (N : FlatDerivedBimodule (B,C))
    (P : FlatDerivedBimodule (C,D)) :=
  (((explicitAssociatorNatIso A B C D).app M).app N).app P

theorem tensorAssociator_hom_as {A B C D : DGAlgebra.Algebra k}
    (M : FlatDerivedBimodule (A,B)) (N : FlatDerivedBimodule (B,C))
    (P : FlatDerivedBimodule (C,D)) :
    (tensorAssociator M N P).hom=
      (toFlatDerived (A,D)).map (flatAssociator M.as.obj N.as.obj P.as.obj).hom := by
  rcases M with ⟨⟨M⟩⟩
  rcases N with ⟨⟨N⟩⟩
  rcases P with ⟨⟨P⟩⟩
  exact explicitAssociator_hom_app A B C D M N P

theorem tensorPentagon (A B C D E : DGAlgebra.Algebra k)
    (M : FlatDerivedBimodule (A,B)) (N : FlatDerivedBimodule (B,C))
    (P : FlatDerivedBimodule (C,D)) (Q : FlatDerivedBimodule (D,E)) :
    ((explicitCurriedTensor A D E).map (tensorAssociator M N P).hom).app Q ≫
      (tensorAssociator M (((explicitCurriedTensor B C D).obj N).obj P) Q).hom ≫
      ((explicitCurriedTensor A B E).obj M).map (tensorAssociator N P Q).hom=
    (tensorAssociator (((explicitCurriedTensor A B C).obj M).obj N) P Q).hom ≫
      (tensorAssociator M N (((explicitCurriedTensor C D E).obj P).obj Q)).hom := by
  rcases M with ⟨⟨M⟩⟩
  rcases N with ⟨⟨N⟩⟩
  rcases P with ⟨⟨P⟩⟩
  rcases Q with ⟨⟨Q⟩⟩
  change ((explicitCurriedTensor A D E).map
    (tensorAssociator ((toFlatDerived (A,B)).obj M) ((toFlatDerived (B,C)).obj N)
      ((toFlatDerived (C,D)).obj P)).hom).app ((toFlatDerived (D,E)).obj Q) ≫ _ ≫ _=_
  simp only [tensorAssociator_hom_as]
  rw [explicitCurriedTensor_map_app_as,explicitCurriedTensor_obj_map_as]
  simp only [←CategoryTheory.Functor.map_comp]
  apply (toFlatDerived (A,E)).congr_map
  simpa only [flatCurried_map_app,flatCurried_obj_map] using
    Bimod.pentagon_bimod M.obj N.obj P.obj Q.obj

theorem tensorTriangle (A B C : DGAlgebra.Algebra k)
    (M : FlatDerivedBimodule (A,B)) (N : FlatDerivedBimodule (B,C)) :
    (tensorAssociator M ((toFlatDerived (B,B)).obj (flatUnit B)) N).hom ≫
      ((explicitCurriedTensor A B C).obj M).map ((explicitLeftUnitorNatIso B C).hom.app N)=
    ((explicitCurriedTensor A B C).map ((explicitRightUnitorNatIso A B).hom.app M)).app N := by
  rcases M with ⟨⟨M⟩⟩
  rcases N with ⟨⟨N⟩⟩
  change (tensorAssociator ((toFlatDerived (A,B)).obj M)
    ((toFlatDerived (B,B)).obj (flatUnit B)) ((toFlatDerived (B,C)).obj N)).hom ≫
    ((explicitCurriedTensor A B C).obj ((toFlatDerived (A,B)).obj M)).map
      ((explicitLeftUnitorNatIso B C).hom.app ((toFlatDerived (B,C)).obj N))=_
  simp only [tensorAssociator_hom_as,explicitLeftUnitor_hom_as,explicitRightUnitor_hom_as]
  rw [explicitCurriedTensor_map_app_as,explicitCurriedTensor_obj_map_as]
  rw [←CategoryTheory.Functor.map_comp]
  apply (toFlatDerived (A,C)).congr_map
  simpa only [flatCurried_map_app,flatCurried_obj_map] using Bimod.triangle_bimod M.obj N.obj

end
end MaoLuCoherence

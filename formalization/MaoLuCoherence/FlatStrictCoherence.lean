import MaoLuCoherence.FlatBifunctor

namespace MaoLuCoherence
open CategoryTheory DGAlgebra
open MaoLuDerivedPairs
noncomputable section
universe u
variable {k : Type u} [Field k]

def flatUnit (A : DGAlgebra.Algebra k) : FlatBimodule (A,A) :=
  ⟨Bimod.regular A,MaoLuDerivedTensor.regular_bimodule_kFlat A⟩

theorem flatCurried_obj_map {A B C : DGAlgebra.Algebra k} (M : FlatBimodule (A,B))
    {N N' : FlatBimodule (B,C)} (g : N ⟶ N') :
    ((flatCurried A B C).obj M).map g=Bimod.whiskerLeft M.obj g := by
  change MaoLuDerivedTensor.tensorMap (𝟙 M.obj) g=_
  simp only [MaoLuDerivedTensor.tensorMap,Bimod.id_whiskerRight_bimod,Category.id_comp]

theorem flatCurried_map_app {A B C : DGAlgebra.Algebra k}
    {M M' : FlatBimodule (A,B)} (f : M ⟶ M') (N : FlatBimodule (B,C)) :
    ((flatCurried A B C).map f).app N=Bimod.whiskerRight f N.obj := by
  change MaoLuDerivedTensor.tensorMap f (𝟙 N.obj)=_
  simp only [MaoLuDerivedTensor.tensorMap,Bimod.whiskerLeft_id_bimod,Category.comp_id]

def flatAssociator {A B C D : DGAlgebra.Algebra k} (M : FlatBimodule (A,B))
    (N : FlatBimodule (B,C)) (P : FlatBimodule (C,D)) :
    ((flatCurried A C D).obj (((flatCurried A B C).obj M).obj N)).obj P ≅
      ((flatCurried A B D).obj M).obj (((flatCurried B C D).obj N).obj P) where
  hom := (Bimod.associatorBimod M.obj N.obj P.obj).hom
  inv := (Bimod.associatorBimod M.obj N.obj P.obj).inv
  hom_inv_id := (Bimod.associatorBimod M.obj N.obj P.obj).hom_inv_id
  inv_hom_id := (Bimod.associatorBimod M.obj N.obj P.obj).inv_hom_id

def flatAssociatorNatIso (A B C D : DGAlgebra.Algebra k) :
    bifunctorComp₁₂ (flatCurried A B C) (flatCurried A C D) ≅
      bifunctorComp₂₃ (flatCurried A B D) (flatCurried B C D) :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun N =>
    NatIso.ofComponents (fun P => flatAssociator M N P)
      (by
        intro P P' f
        change ((flatCurried A C D).obj _).map f ≫ _=
          _ ≫ ((flatCurried A B D).obj M).map (((flatCurried B C D).obj N).map f)
        simp only [flatCurried_obj_map]
        letI : Bicategory (DGAlgebra.Algebra k) := Bimod.monBicategory
        exact Bicategory.associator_naturality_right (B := DGAlgebra.Algebra k) M.obj N.obj f))
    (by
      intro N N' f
      ext P
      change ((flatCurried A C D).map (((flatCurried A B C).obj M).map f)).app P ≫ _=
        _ ≫ ((flatCurried A B D).obj M).map (((flatCurried B C D).map f).app P)
      simp only [flatCurried_obj_map,flatCurried_map_app]
      letI : Bicategory (DGAlgebra.Algebra k) := Bimod.monBicategory
      exact Bicategory.associator_naturality_middle (B := DGAlgebra.Algebra k) M.obj f P.obj))
    (by
      intro M M' f
      ext N P
      change ((flatCurried A C D).map (((flatCurried A B C).map f).app N)).app P ≫ _=
        _ ≫ ((flatCurried A B D).map f).app _
      simp only [flatCurried_map_app]
      letI : Bicategory (DGAlgebra.Algebra k) := Bimod.monBicategory
      exact Bicategory.associator_naturality_left (B := DGAlgebra.Algebra k) f N.obj P.obj)

def flatLeftUnitor {A B : DGAlgebra.Algebra k} (M : FlatBimodule (A,B)) :
    ((flatCurried A A B).obj (flatUnit A)).obj M ≅ M where
  hom := (Bimod.leftUnitorBimod M.obj).hom
  inv := (Bimod.leftUnitorBimod M.obj).inv
  hom_inv_id := (Bimod.leftUnitorBimod M.obj).hom_inv_id
  inv_hom_id := (Bimod.leftUnitorBimod M.obj).inv_hom_id

def flatLeftUnitorNatIso (A B : DGAlgebra.Algebra k) :
    (flatCurried A A B).obj (flatUnit A) ≅ 𝟭 (FlatBimodule (A,B)) :=
  NatIso.ofComponents flatLeftUnitor (by
    intro M N f
    change ((flatCurried A A B).obj (flatUnit A)).map f ≫ _=_ ≫ f
    rw [flatCurried_obj_map]
    letI : Bicategory (DGAlgebra.Algebra k) := Bimod.monBicategory
    exact Bicategory.leftUnitor_naturality (B := DGAlgebra.Algebra k) f)

def flatRightUnitor {A B : DGAlgebra.Algebra k} (M : FlatBimodule (A,B)) :
    ((flatCurried A B B).obj M).obj (flatUnit B) ≅ M where
  hom := (Bimod.rightUnitorBimod M.obj).hom
  inv := (Bimod.rightUnitorBimod M.obj).inv
  hom_inv_id := (Bimod.rightUnitorBimod M.obj).hom_inv_id
  inv_hom_id := (Bimod.rightUnitorBimod M.obj).inv_hom_id

def flatRightUnitorNatIso (A B : DGAlgebra.Algebra k) :
    (flatCurried A B B).flip.obj (flatUnit B) ≅ 𝟭 (FlatBimodule (A,B)) :=
  NatIso.ofComponents flatRightUnitor (by
    intro M N f
    change ((flatCurried A B B).map f).app (flatUnit B) ≫ _=_ ≫ f
    rw [flatCurried_map_app]
    letI : Bicategory (DGAlgebra.Algebra k) := Bimod.monBicategory
    exact Bicategory.rightUnitor_naturality (B := DGAlgebra.Algebra k) f)

end
end MaoLuCoherence

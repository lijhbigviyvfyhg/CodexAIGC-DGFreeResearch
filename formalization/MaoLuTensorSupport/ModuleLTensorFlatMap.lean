import MaoLuTensorSupport.ModuleLTensorFlat

universe u v u₁ u₂ v₁ v₂
open CategoryTheory CategoryTheory.Functor HomologicalComplex
noncomputable section
namespace DGAlgebra

theorem natTrans_map_isIso {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {F G : C ⥤ D} (τ : F ⟶ G) {X Y : C} (f : X ⟶ Y)
    [IsIso (τ.app X)] [IsIso (τ.app Y)] [IsIso (F.map f)] : IsIso (G.map f) := by
  letI : IsIso (τ.app X ≫ G.map f) := by
    rw [← τ.naturality f]
    infer_instance
  exact IsIso.of_isIso_comp_left (τ.app X) (G.map f)

variable {R : Type u} [CommRing R] (A : Algebra R)
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

theorem relativeTensorToDerived_map_isIso_of_left_flat
    {M M' : ModuleHomotopyCategory (oppositeAlgebra A)} {N N' : ModuleHomotopyCategory A}
    (f : M ⟶ M') (g : N ⟶ N')
    (hf : homotopyQuasiIsomorphisms (oppositeAlgebra A) f) (hg : homotopyQuasiIsomorphisms A g)
    (hN : homotopyKFlat A N) (hN' : homotopyKFlat A N') :
    IsIso ((relativeTensorToDerived A).map ((f, g) : (M, N) ⟶ (M', N'))) := by
  letI := derivedRelativeTensorCounit_isIso_of_left_flat A M N hN
  letI := derivedRelativeTensorCounit_isIso_of_left_flat A M' N' hN'
  letI := (homotopyToDerived_map_isIso_iff (oppositeAlgebra A) f).2 hf
  letI := (homotopyToDerived_map_isIso_iff A g).2 hg
  letI : IsIso ((((homotopyToDerived (oppositeAlgebra A)).prod (homotopyToDerived A)) ⋙
      derivedRelativeTensor A).map ((f, g) : (M, N) ⟶ (M', N'))) := by
    let e := (asIso ((homotopyToDerived (oppositeAlgebra A)).map f)).prod
      (asIso ((homotopyToDerived A).map g))
    exact Functor.map_isIso (derivedRelativeTensor A) e.hom
  exact natTrans_map_isIso (derivedRelativeTensorCounit A) ((f, g) : (M, N) ⟶ (M', N'))

theorem relativeTensorToDerived_map_isIso_of_right_flat
    {M M' : ModuleHomotopyCategory (oppositeAlgebra A)} {N N' : ModuleHomotopyCategory A}
    (f : M ⟶ M') (g : N ⟶ N')
    (hf : homotopyQuasiIsomorphisms (oppositeAlgebra A) f) (hg : homotopyQuasiIsomorphisms A g)
    (hM : IsRightKFlat ((rightModuleOppositeEquivalence A).inverse.obj M.as))
    (hM' : IsRightKFlat ((rightModuleOppositeEquivalence A).inverse.obj M'.as)) :
    IsIso ((relativeTensorToDerived A).map ((f, g) : (M, N) ⟶ (M', N'))) := by
  letI := derivedRelativeTensorCounit_isIso_of_right_flat A M N hM
  letI := derivedRelativeTensorCounit_isIso_of_right_flat A M' N' hM'
  letI := (homotopyToDerived_map_isIso_iff (oppositeAlgebra A) f).2 hf
  letI := (homotopyToDerived_map_isIso_iff A g).2 hg
  letI : IsIso ((((homotopyToDerived (oppositeAlgebra A)).prod (homotopyToDerived A)) ⋙
      derivedRelativeTensor A).map ((f, g) : (M, N) ⟶ (M', N'))) := by
    let e := (asIso ((homotopyToDerived (oppositeAlgebra A)).map f)).prod
      (asIso ((homotopyToDerived A).map g))
    exact Functor.map_isIso (derivedRelativeTensor A) e.hom
  exact natTrans_map_isIso (derivedRelativeTensorCounit A) ((f, g) : (M, N) ⟶ (M', N'))

def functorProdIdCompIso {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {E : Type*} [Category E] (F : C × D ⥤ E) : (𝟭 C).prod (𝟭 D) ⋙ F ≅ F :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

def relativeTensorRightModelIso :
    Functor.uncurry.obj (relativeTensorFunctor A) ≅
      (((rightModuleToOpposite A) ⋙ (rightModuleOppositeEquivalence A).inverse).prod
        (𝟭 (LeftModule A))) ⋙ Functor.uncurry.obj (relativeTensorFunctor A) :=
  (functorProdIdCompIso (Functor.uncurry.obj (relativeTensorFunctor A))).symm ≪≫
    isoWhiskerRight (NatIso.prod (rightModuleOppositeEquivalence A).unitIso (Iso.refl (𝟭 (LeftModule A))))
    (Functor.uncurry.obj (relativeTensorFunctor A))

end DGAlgebra



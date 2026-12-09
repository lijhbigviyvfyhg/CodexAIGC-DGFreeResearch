import MaoLuTensorSupport.ModuleDGFunctorConeIso
import MaoLuDGSupport.ModuleDGFunctorHomotopy
import DGAlgebra.ModuleTelescope
import Mathlib.CategoryTheory.Adjunction.Additive

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A)
  {G : Complex.{u,u} R ⥤ LeftModule A} (adj : F.toFunctor ⊣ G)

theorem adjunction_transpose_nullHomotopic {N : LeftModule A} {I : Complex.{u,u} R}
    (f : F.toFunctor.obj N ⟶ I) (hf : Nonempty (Homotopy f 0)) :
    ModuleHomotopic (adj.homEquiv N I f) 0 := by
  obtain ⟨h⟩ := hf
  obtain ⟨s, hs⟩ := (Cochain.equivHomotopy f 0) h
  have hs' : δ (-1) 0 s = Cochain.ofHom (F.toFunctor.map (𝟙 N) ≫ f) := by
    simpa only [Cochain.ofHom_zero, add_zero, CategoryTheory.Functor.map_id,
      Category.id_comp] using hs.symm
  let k : CochainComplex.mappingCone (F.toFunctor.map (𝟙 N)) ⟶ I :=
    CochainComplex.mappingCone.desc (F.toFunctor.map (𝟙 N)) s f hs'
  let k' : F.toFunctor.obj (moduleCone (𝟙 N)) ⟶ I := (F.coneIso (𝟙 N)).inv ≫ k
  have hi : CochainComplex.mappingCone.inr (F.toFunctor.map (𝟙 N)) ≫ (F.coneIso (𝟙 N)).hom =
      F.toFunctor.map (moduleConeInr (𝟙 N)) :=
    CochainComplex.mappingCone.inr_desc _ _ _ (F.coneInl_differential (𝟙 N))
  have hk : F.toFunctor.map (moduleConeInr (𝟙 N)) ≫ k' = f := by
    change F.toFunctor.map (moduleConeInr (𝟙 N)) ≫ (F.coneIso (𝟙 N)).inv ≫ k = f
    rw [← hi, Category.assoc, Iso.hom_inv_id_assoc]
    exact CochainComplex.mappingCone.inr_desc _ _ _ _
  have hfac : moduleConeInr (𝟙 N) ≫ adj.homEquiv (moduleCone (𝟙 N)) I k' =
      adj.homEquiv N I f := by
    rw [← adj.homEquiv_naturality_left, hk]
  have hh := (moduleCone_comp_inr_nullHomotopic (𝟙 N)).compRight
    (adj.homEquiv (moduleCone (𝟙 N)) I k')
  simpa only [Category.id_comp, Limits.zero_comp, hfac] using hh

theorem adjunction_transpose_homotopic {N : LeftModule A} {I : Complex.{u,u} R}
    {f g : F.toFunctor.obj N ⟶ I} (hf : Nonempty (Homotopy f g)) :
    ModuleHomotopic (adj.homEquiv N I f) (adj.homEquiv N I g) := by
  obtain ⟨h⟩ := hf
  have heq : (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (f - g) =
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map 0 := by
    rw [Functor.map_sub, HomotopyCategory.eq_of_homotopy f g h, sub_self, Functor.map_zero]
  have hn : Nonempty (Homotopy (f - g) 0) := ⟨HomotopyCategory.homotopyOfEq _ _ heq⟩
  have ht := F.adjunction_transpose_nullHomotopic adj (f - g) hn
  rw [adj.homAddEquiv_sub] at ht
  exact (moduleHomotopic_sub_zero_iff _ _).1 ht

include F adj in
theorem rightAdjoint_homotopic {K L : Complex.{u,u} R} {f g : K ⟶ L}
    (h : Homotopy f g) : ModuleHomotopic (G.map f) (G.map g) := by
  have ht := F.adjunction_transpose_homotopic adj ⟨h.compLeft (adj.counit.app K)⟩
  simpa only [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    adj.right_triangle_components, Category.id_comp] using ht

def rightAdjointHomotopy :
    HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) ⥤ ModuleHomotopyCategory A :=
  CategoryTheory.Quotient.lift (_root_.homotopic (ModuleCat R) (ComplexShape.up ℤ))
    (G ⋙ toModuleHomotopy A) (fun _ _ _ _ ⟨h⟩ =>
      (toModuleHomotopy_map_eq_iff A _ _).2 (F.rightAdjoint_homotopic adj h))

def rightAdjointHomotopyFactors :
    HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ) ⋙ F.rightAdjointHomotopy adj ≅
      G ⋙ toModuleHomotopy A :=
  CategoryTheory.Quotient.lift.isLift _ _ _

end DGAlgebra.ModuleDGFunctor

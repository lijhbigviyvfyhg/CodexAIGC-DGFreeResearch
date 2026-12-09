import DGAlgebra.ModuleConeDesc
import Mathlib.CategoryTheory.Adjunction.Basic

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleForgetAdjunction_transpose_nullHomotopic
    {G : Complex.{u, u} R ⥤ LeftModule A} (adj : forgetModule A ⊣ G)
    {N : LeftModule A} {I : Complex.{u, u} R} (f : N.X ⟶ I) (hf : Nonempty (Homotopy f 0)) :
    ModuleHomotopic (adj.homEquiv N I f) 0 := by
  obtain ⟨h⟩ := hf
  obtain ⟨s, hs⟩ := (Cochain.equivHomotopy f 0) h
  have hs' : δ (-1) 0 s = Cochain.ofHom ((𝟙 N.X) ≫ f) := by
    simpa only [Cochain.ofHom_zero, add_zero, Category.id_comp] using hs.symm
  let k : (moduleCone (𝟙 N)).X ⟶ I := CochainComplex.mappingCone.desc (𝟙 N.X) s f hs'
  have hk : (forgetModule A).map (moduleConeInr (𝟙 N)) ≫ k = f :=
    CochainComplex.mappingCone.inr_desc (𝟙 N.X) s f hs'
  have hfac : moduleConeInr (𝟙 N) ≫ adj.homEquiv (moduleCone (𝟙 N)) I k =
      adj.homEquiv N I f := by
    rw [← adj.homEquiv_naturality_left, hk]
  have hh := (moduleCone_comp_inr_nullHomotopic (𝟙 N)).compRight
    (adj.homEquiv (moduleCone (𝟙 N)) I k)
  simpa only [Category.id_comp, Limits.zero_comp, hfac] using hh

end DGAlgebra

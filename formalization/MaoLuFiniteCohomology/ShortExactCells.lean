import MaoLuFiniteCohomology.Support.ModuleShortExactTriangle
import MaoLuKoszulGenerators

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DGAlgebra
noncomputable section
variable {k : Type} [CommRing k] (A : DGAlgebra.Algebra k)

def strictDerivedBackIso (M : LeftModule A) :
    (derivedEquivalence A).inverse.obj ((strictToHomotopyDerived A).obj M) ≅
      (toDerived A).obj M :=
  (derivedEquivalence A).inverse.mapIso ((derivedEquivalenceFunctorFactors A).app M).symm ≪≫
    ((derivedEquivalence A).unitIso.app ((toDerived A).obj M)).symm

theorem strictShortExact_property_middle (P : ObjectProperty (Derived A))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    (S : ShortComplex (LeftModule A)) (hS : S.ShortExact)
    (h1 : P ((toDerived A).obj S.X₁)) (h3 : P ((toDerived A).obj S.X₃)) :
    P ((toDerived A).obj S.X₂) := by
  let E := (derivedEquivalence A).inverse
  let T := moduleShortExactTriangle S hS
  have hT := E.map_distinguished T (moduleShortExactTriangle_distinguished S hS)
  have hmid := P.ext_of_isTriangulatedClosed₂ (E.mapTriangle.obj T) hT
    (P.prop_of_iso (strictDerivedBackIso A S.X₁).symm h1)
    (P.prop_of_iso (strictDerivedBackIso A S.X₃).symm h3)
  exact P.prop_of_iso (strictDerivedBackIso A S.X₂) hmid

theorem module_isZero_of_components (M : LeftModule A)
    (hM : ∀ q : ℤ, IsZero (M.X.X q)) : IsZero M := by
  apply (IsZero.iff_id_eq_zero M).2
  apply Mod_.hom_ext
  apply HomologicalComplex.hom_ext
  intro q
  exact (hM q).eq_of_src _ _

theorem cokernel_component_epi {M N : LeftModule A} (f : M ⟶ N) (q : ℤ) :
    Epi ((cokernel.π f).hom.f q) := by
  have h : Epi ((forgetModule A ⋙ HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) q).map
      (cokernel.π f)) := inferInstance
  exact h

theorem cokernel_component_zero {M N : LeftModule A} (f : M ⟶ N) (q : ℤ)
    (hN : IsZero (N.X.X q)) : IsZero ((cokernel f).X.X q) := by
  letI := cokernel_component_epi A f q
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_epi ((cokernel.π f).hom.f q)).1
  rw [Category.comp_id, comp_zero]
  exact hN.eq_of_src _ _

end
end MaoLuFiniteCohomology


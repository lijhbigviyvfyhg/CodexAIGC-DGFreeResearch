import MaoLuDerivedTensor.FlatCategory
import MaoLuDerivedTensor.ProjectiveCylinder

namespace MaoLuDerivedTensor
open CategoryTheory HomologicalComplex DGAlgebra Limits
noncomputable section
universe u
variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

def flatEObject (P : LeftModule (MaoLuBimod.enveloping A A))
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P)) : FlatBimodule A :=
  ⟨MaoLuBimod.fromEnvelopingBimod P,hP⟩

def flatEMap {P N : LeftModule (MaoLuBimod.enveloping A A)}
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P))
    (hN : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod N)) (f : P ⟶ N) :
    flatEObject A P hP ⟶ flatEObject A N hN :=
  (MaoLuBimod.fromEnvelopingFunctor A A).map f

theorem flatEMap_comp {P N L : LeftModule (MaoLuBimod.enveloping A A)}
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P))
    (hN : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod N))
    (hL : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod L)) (f : P ⟶ N) (g : N ⟶ L) :
    flatEMap A hP hN f ≫ flatEMap A hN hL g=flatEMap A hP hL (f ≫ g) := rfl

theorem flatEMap_id (P : LeftModule (MaoLuBimod.enveloping A A))
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P)) :
    flatEMap A hP hP (𝟙 P)=𝟙 (flatEObject A P hP) := rfl

theorem flat_map_eq_of_homotopic {P N : LeftModule (MaoLuBimod.enveloping A A)}
    (hP : IsKProjective P) (hN : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod N))
    {f g : P ⟶ N} (h : ModuleHomotopic f g) :
    (toFlatDerived A).map (flatEMap A (fromEnveloping_kFlat A A P hP) hN f)=
      (toFlatDerived A).map (flatEMap A (fromEnveloping_kFlat A A P hP) hN g) := by
  let hPf := fromEnveloping_kFlat A A P hP
  let hCf := fromEnveloping_kFlat A A (moduleCylinder P) (projective_moduleCylinder P hP)
  let p := flatEMap A hCf hPf (moduleCylinderπ P)
  let i₀ := flatEMap A hPf hCf (moduleCylinderι₀ P)
  let i₁ := flatEMap A hPf hCf (moduleCylinderι₁ P)
  have hp : flatQuasiIsomorphisms A p := moduleCylinderπ_quasiIso P
  letI : IsIso ((toFlatDerived A).map p) := Localization.inverts _ _ p hp
  have hi₀ : i₀ ≫ p=𝟙 _ := by
    change flatEMap A hPf hCf (moduleCylinderι₀ P) ≫ flatEMap A hCf hPf (moduleCylinderπ P)=_
    rw [flatEMap_comp,moduleCylinderι₀_π,flatEMap_id]
  have hi₁ : i₁ ≫ p=𝟙 _ := by
    change flatEMap A hPf hCf (moduleCylinderι₁ P) ≫ flatEMap A hCf hPf (moduleCylinderπ P)=_
    rw [flatEMap_comp,moduleCylinderι₁_π,flatEMap_id]
  have hi : (toFlatDerived A).map i₀=(toFlatDerived A).map i₁ := by
    apply (cancel_mono ((toFlatDerived A).map p)).1
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,hi₀,hi₁]
  obtain ⟨v,hv₀,hv₁⟩ := h.cylinder_desc
  rw [← hv₀,← hv₁,← flatEMap_comp A hPf hCf hN,← flatEMap_comp A hPf hCf hN,
    CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,hi]

end
end MaoLuDerivedTensor

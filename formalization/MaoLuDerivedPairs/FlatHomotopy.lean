import MaoLuDerivedPairs.FlatCategory
import MaoLuDerivedTensor.ProjectiveCylinder

namespace MaoLuDerivedPairs
open CategoryTheory HomologicalComplex DGAlgebra Limits
open MaoLuDerivedTensor
noncomputable section
universe u
variable {k : Type u} [Field k] (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k)

def flatEObject (P : LeftModule (MaoLuBimod.enveloping p.1 p.2))
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P)) : FlatBimodule p :=
  ⟨MaoLuBimod.fromEnvelopingBimod P,hP⟩

def flatEMap {P N : LeftModule (MaoLuBimod.enveloping p.1 p.2)}
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P))
    (hN : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod N)) (f : P ⟶ N) :
    flatEObject p P hP ⟶ flatEObject p N hN :=
  (MaoLuBimod.fromEnvelopingFunctor p.1 p.2).map f

theorem flatEMap_comp {P N L : LeftModule (MaoLuBimod.enveloping p.1 p.2)}
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P))
    (hN : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod N))
    (hL : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod L)) (f : P ⟶ N) (g : N ⟶ L) :
    flatEMap p hP hN f ≫ flatEMap p hN hL g=flatEMap p hP hL (f ≫ g) := rfl

theorem flatEMap_id (P : LeftModule (MaoLuBimod.enveloping p.1 p.2))
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P)) :
    flatEMap p hP hP (𝟙 P)=𝟙 (flatEObject p P hP) := rfl

theorem flat_map_eq_of_homotopic {P N : LeftModule (MaoLuBimod.enveloping p.1 p.2)}
    (hP : IsKProjective P) (hN : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod N))
    {f g : P ⟶ N} (h : ModuleHomotopic f g) :
    (toFlatDerived p).map (flatEMap p (fromEnveloping_kFlat p.1 p.2 P hP) hN f)=
      (toFlatDerived p).map (flatEMap p (fromEnveloping_kFlat p.1 p.2 P hP) hN g) := by
  let hPf := fromEnveloping_kFlat p.1 p.2 P hP
  let hCf := fromEnveloping_kFlat p.1 p.2 (moduleCylinder P) (projective_moduleCylinder P hP)
  let projection := flatEMap p hCf hPf (moduleCylinderπ P)
  let i₀ := flatEMap p hPf hCf (moduleCylinderι₀ P)
  let i₁ := flatEMap p hPf hCf (moduleCylinderι₁ P)
  have hp : flatQuasiIsomorphisms p projection := moduleCylinderπ_quasiIso P
  letI : IsIso ((toFlatDerived p).map projection) := Localization.inverts _ _ projection hp
  letI : Mono ((toFlatDerived p).map projection) := IsIso.mono_of_iso _
  have hi₀ : i₀ ≫ projection=𝟙 _ := by
    change flatEMap p hPf hCf (moduleCylinderι₀ P) ≫ flatEMap p hCf hPf (moduleCylinderπ P)=_
    rw [flatEMap_comp,moduleCylinderι₀_π,flatEMap_id]
  have hi₁ : i₁ ≫ projection=𝟙 _ := by
    change flatEMap p hPf hCf (moduleCylinderι₁ P) ≫ flatEMap p hCf hPf (moduleCylinderπ P)=_
    rw [flatEMap_comp,moduleCylinderι₁_π,flatEMap_id]
  have hi : (toFlatDerived p).map i₀=(toFlatDerived p).map i₁ := by
    apply (cancel_mono ((toFlatDerived p).map projection)).1
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,hi₀,hi₁]
  obtain ⟨v,hv₀,hv₁⟩ := h.cylinder_desc
  rw [← hv₀,← hv₁,← flatEMap_comp p hPf hCf hN,← flatEMap_comp p hPf hCf hN,
    CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,hi]

end
end MaoLuDerivedPairs

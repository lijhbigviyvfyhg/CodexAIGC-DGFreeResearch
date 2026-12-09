import MaoLuDerivedPairs.FlatHomotopy

namespace MaoLuDerivedPairs
open CategoryTheory DGAlgebra
open MaoLuDerivedTensor
noncomputable section
universe u
variable {k : Type u} [Field k] (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k)

def homotopyRepresentative {B : DGAlgebra.Algebra k} {P N : ModuleHomotopyCategory B} (f : P ⟶ N) :
    P.as ⟶ N.as := Classical.choose ((toModuleHomotopy B).map_surjective f)

theorem homotopyRepresentative_spec {B : DGAlgebra.Algebra k} {P N : ModuleHomotopyCategory B} (f : P ⟶ N) :
    (toModuleHomotopy B).map (homotopyRepresentative f)=f :=
  Classical.choose_spec ((toModuleHomotopy B).map_surjective f)

def projectiveFlatProof (P : KProjectiveCategory (MaoLuBimod.enveloping p.1 p.2)) :
    IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P.obj.as) :=
  fromEnveloping_kFlat p.1 p.2 P.obj.as ((isKProjective_iff _).2 P.property)

def projectiveToFlatDerived : KProjectiveCategory (MaoLuBimod.enveloping p.1 p.2) ⥤ FlatDerivedBimodule p where
  obj P := (toFlatDerived p).obj (flatEObject p P.obj.as (projectiveFlatProof p P))
  map {P N} f := (toFlatDerived p).map (flatEMap p (projectiveFlatProof p P) (projectiveFlatProof p N)
    (homotopyRepresentative f))
  map_id P := by
    have hh : ModuleHomotopic (homotopyRepresentative (𝟙 P.obj)) (𝟙 P.obj.as) := by
      apply (toModuleHomotopy_map_eq_iff _ _ _).1
      rw [homotopyRepresentative_spec,CategoryTheory.Functor.map_id]
      rfl
    have he := flat_map_eq_of_homotopic p ((isKProjective_iff _).2 P.property)
      (projectiveFlatProof p P) hh
    simpa only [flatEMap_id,CategoryTheory.Functor.map_id] using he
  map_comp {P N L} f g := by
    have hh : ModuleHomotopic (homotopyRepresentative (f ≫ g))
        (homotopyRepresentative f ≫ homotopyRepresentative g) := by
      apply (toModuleHomotopy_map_eq_iff _ _ _).1
      rw [CategoryTheory.Functor.map_comp,homotopyRepresentative_spec,
        homotopyRepresentative_spec,homotopyRepresentative_spec]
    have he := flat_map_eq_of_homotopic p ((isKProjective_iff _).2 P.property)
      (projectiveFlatProof p L) hh
    rw [← flatEMap_comp p (projectiveFlatProof p P) (projectiveFlatProof p N) (projectiveFlatProof p L),
      CategoryTheory.Functor.map_comp] at he
    exact he

end
end MaoLuDerivedPairs

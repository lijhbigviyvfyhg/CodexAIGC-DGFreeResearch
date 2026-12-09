import MaoLuDerivedTensor.FlatHomotopy

namespace MaoLuDerivedTensor
open CategoryTheory DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

def homotopyRepresentative {B : DGAlgebra.Algebra k} {P N : ModuleHomotopyCategory B} (f : P ⟶ N) :
    P.as ⟶ N.as := Classical.choose ((toModuleHomotopy B).map_surjective f)

theorem homotopyRepresentative_spec {B : DGAlgebra.Algebra k} {P N : ModuleHomotopyCategory B} (f : P ⟶ N) :
    (toModuleHomotopy B).map (homotopyRepresentative f)=f :=
  Classical.choose_spec ((toModuleHomotopy B).map_surjective f)

def projectiveFlatProof (P : KProjectiveCategory (MaoLuBimod.enveloping A A)) :
    IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P.obj.as) :=
  fromEnveloping_kFlat A A P.obj.as ((isKProjective_iff _).2 P.property)

def projectiveToFlatDerived : KProjectiveCategory (MaoLuBimod.enveloping A A) ⥤ FlatDerivedBimodule A where
  obj P := (toFlatDerived A).obj (flatEObject A P.obj.as (projectiveFlatProof A P))
  map {P N} f := (toFlatDerived A).map (flatEMap A (projectiveFlatProof A P) (projectiveFlatProof A N)
    (homotopyRepresentative f))
  map_id P := by
    have hh : ModuleHomotopic (homotopyRepresentative (𝟙 P.obj)) (𝟙 P.obj.as) := by
      apply (toModuleHomotopy_map_eq_iff _ _ _).1
      rw [homotopyRepresentative_spec,CategoryTheory.Functor.map_id]
      rfl
    have he := flat_map_eq_of_homotopic A ((isKProjective_iff _).2 P.property)
      (projectiveFlatProof A P) hh
    simpa only [flatEMap_id,CategoryTheory.Functor.map_id] using he
  map_comp {P N L} f g := by
    have hh : ModuleHomotopic (homotopyRepresentative (f ≫ g))
        (homotopyRepresentative f ≫ homotopyRepresentative g) := by
      apply (toModuleHomotopy_map_eq_iff _ _ _).1
      rw [CategoryTheory.Functor.map_comp,homotopyRepresentative_spec,
        homotopyRepresentative_spec,homotopyRepresentative_spec]
    have he := flat_map_eq_of_homotopic A ((isKProjective_iff _).2 P.property)
      (projectiveFlatProof A L) hh
    rw [← flatEMap_comp A (projectiveFlatProof A P) (projectiveFlatProof A N) (projectiveFlatProof A L),
      CategoryTheory.Functor.map_comp] at he
    exact he

end
end MaoLuDerivedTensor

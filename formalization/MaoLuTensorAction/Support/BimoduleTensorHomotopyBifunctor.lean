import MaoLuTensorAction.Support.BimoduleTensorBifunctor
import MaoLuTensorAction.Support.BimoduleHomotopy

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleTensorHomotopyNatTrans {P Q : Bimod B A} (f : P ⟶ Q) :
    bimoduleTensorHomotopy P ⟶ bimoduleTensorHomotopy Q where
  app M := (toModuleHomotopy B).map (bimoduleTensorMap f M.as)
  naturality := by
    rintro ⟨M⟩ ⟨N⟩ g
    obtain ⟨g, rfl⟩ := (toModuleHomotopy A).map_surjective g
    change (toModuleHomotopy B).map ((bimoduleTensorModuleFunctor P).map g) ≫
        (toModuleHomotopy B).map (bimoduleTensorMap f N) =
      (toModuleHomotopy B).map (bimoduleTensorMap f M) ≫
        (toModuleHomotopy B).map ((bimoduleTensorModuleFunctor Q).map g)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (toModuleHomotopy B).map ((bimoduleTensorModuleNatTrans f).naturality g)

theorem bimoduleTensorHomotopyNatTrans_id (P : Bimod B A) :
    bimoduleTensorHomotopyNatTrans (𝟙 P) = 𝟙 (bimoduleTensorHomotopy P) := by
  apply NatTrans.ext
  funext M
  change (toModuleHomotopy B).map (bimoduleTensorMap (𝟙 P) M.as) = 𝟙 _
  rw [bimoduleTensorMap_id]
  exact (toModuleHomotopy B).map_id _

theorem bimoduleTensorHomotopyNatTrans_comp {P Q S : Bimod B A} (f : P ⟶ Q) (g : Q ⟶ S) :
    bimoduleTensorHomotopyNatTrans (f ≫ g) =
      bimoduleTensorHomotopyNatTrans f ≫ bimoduleTensorHomotopyNatTrans g := by
  apply NatTrans.ext
  funext M
  change (toModuleHomotopy B).map (bimoduleTensorMap (f ≫ g) M.as) =
    (toModuleHomotopy B).map (bimoduleTensorMap f M.as) ≫
      (toModuleHomotopy B).map (bimoduleTensorMap g M.as)
  rw [bimoduleTensorMap_comp, Functor.map_comp]

def bimoduleTensorHomotopyBifunctor (B A : Algebra R) :
    Bimod B A ⥤ ModuleHomotopyCategory A ⥤ ModuleHomotopyCategory B where
  obj := bimoduleTensorHomotopy
  map := bimoduleTensorHomotopyNatTrans
  map_id := bimoduleTensorHomotopyNatTrans_id
  map_comp := bimoduleTensorHomotopyNatTrans_comp

end DGAlgebra


import MaoLuEnvelope.FieldTensorQuasiIso

namespace MaoLuEnvelope
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A A' B B' : DGAlgebra.Algebra R}

def envelopingMap (f : A ⟶ A') (g : B ⟶ B') :
    MaoLuBimod.enveloping A B ⟶ MaoLuBimod.enveloping A' B' :=
  f ⊗ₘ (MaoLuBimod.oppositeFunctor.map g)

theorem envelopingMap_hom (f : A ⟶ A') (g : B ⟶ B') :
    (envelopingMap f g).hom=f.hom ⊗ₘ g.hom := rfl

theorem envelopingMap_id (A B : DGAlgebra.Algebra R) :
    envelopingMap (𝟙 A) (𝟙 B)=𝟙 (MaoLuBimod.enveloping A B) := by
  dsimp only [envelopingMap]
  rw [CategoryTheory.Functor.map_id]
  exact id_tensorHom_id A (MaoLuBimod.opposite B)

theorem envelopingMap_comp {A'' B'' : DGAlgebra.Algebra R}
    (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    envelopingMap (f ≫ f') (g ≫ g')=envelopingMap f g ≫ envelopingMap f' g' := by
  dsimp only [envelopingMap]
  rw [CategoryTheory.Functor.map_comp,tensor_comp]

variable {k : Type u} [Field k] {C C' D D' : DGAlgebra.Algebra k}

theorem envelopingMap_quasiIso (f : C ⟶ C') (g : D ⟶ D')
    (hf : QuasiIso f.hom) (hg : QuasiIso g.hom) : QuasiIso (envelopingMap f g).hom := by
  rw [envelopingMap_hom]
  exact field_tensorMap_quasiIso f.hom g.hom hf hg

end
end MaoLuEnvelope

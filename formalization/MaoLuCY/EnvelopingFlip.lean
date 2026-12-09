import MaoLuCY.MonoidOpposite
import MaoLuCY.FlipProduct

namespace MaoLuCY
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 100000

theorem envelopingFlip_unit (A : DGAlgebra.Algebra R) :
    algebraUnitMap (opposite (enveloping A A)) ≫ braidMap A.X A.X=
      algebraUnitMap (enveloping A A) := by
  change η[(opposite (enveloping A A)).X] ≫ braidMap A.X A.X=η[(enveloping A A).X]
  rw [opposite_one]
  change ((λ_ (𝟙_ (DGAlgebra.Complex R))).inv ≫ (η[A.X] ⊗ₘ η[(opposite A).X])) ≫
    braidMap A.X A.X=(λ_ (𝟙_ (DGAlgebra.Complex R))).inv ≫ (η[A.X] ⊗ₘ η[(opposite A).X])
  rw [opposite_one]
  exact selfTensorUnit_braid A

theorem envelopingFlip_mul (A : DGAlgebra.Algebra R) :
    algebraMulMap (opposite (enveloping A A)) ≫ braidMap A.X A.X=
      (braidMap A.X A.X ⊗ₘ braidMap A.X A.X) ≫ algebraMulMap (enveloping A A) := by
  apply tensor_pair_hom_ext (K:=A.X) (L:=A.X)
  intro i j k l q h a b c d
  change (braidMap A.X A.X).f q
      (mulElem (opposite (enveloping A A)) (i+j) (k+l) q h
        (tmul A.X A.X i j (i+j) rfl a b) (tmul A.X A.X k l (k+l) rfl c d))=
    (DGAlgebra.multiplication (enveloping A A)).f q
      ((braidMap A.X A.X ⊗ₘ braidMap A.X A.X).f q
        (tmul (A.X ⊗ A.X) (A.X ⊗ A.X) (i+j) (k+l) q h
          (tmul A.X A.X i j (i+j) rfl a b) (tmul A.X A.X k l (k+l) rfl c d)))
  rw [tmul_map]
  exact envelopingFlip_mul_pure A i j k l q h a b c d

/-- The canonical graded anti-isomorphism switches the two tensor factors with their Koszul sign. -/
def envelopingFlip (A : DGAlgebra.Algebra R) : opposite (enveloping A A) ≅ enveloping A A :=
  Mon_.mkIso (braidIso A.X A.X) (envelopingFlip_unit A) (envelopingFlip_mul A)

@[simp] theorem envelopingFlip_hom (A : DGAlgebra.Algebra R) :
    (envelopingFlip A).hom.hom=braidMap A.X A.X := rfl

@[simp] theorem envelopingFlip_inv (A : DGAlgebra.Algebra R) :
    (envelopingFlip A).inv.hom=braidMap A.X A.X := rfl

end
end MaoLuCY

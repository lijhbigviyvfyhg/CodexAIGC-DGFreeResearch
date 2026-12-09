import MaoLuCY.DiagonalRight
import MaoLuDual.DiagonalAugmentation

namespace MaoLuCY
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 200000

theorem envelopingFlip_left (A : DGAlgebra.Algebra R) :
    (envelopingLeftMap A A).hom ≫ braidMap A.X A.X=(envelopingRightMap A A).hom := by
  rw [envelopingLeftMap_hom,envelopingRightMap_hom]
  change ((ρ_ A.X).inv ≫ A.X ◁ (unitMorphism A).hom) ≫ (β_ A.X A.X).hom=_
  rw [Category.assoc,BraidedCategory.braiding_naturality_right,braiding_tensorUnit_right]
  simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  rfl

theorem envelopingFlip_right (A : DGAlgebra.Algebra R) :
    (envelopingRightMap A A).hom ≫ braidMap A.X A.X=(envelopingLeftMap A A).hom := by
  have h := congrArg (fun f : A.X ⟶ A.X ⊗ A.X => f ≫ braidMap A.X A.X)
    (envelopingFlip_left A)
  simpa only [Category.assoc,braidMap_involutive,Category.comp_id] using h.symm

theorem envelopingFlip_oddDifference (A : DGAlgebra.Algebra R) (x : A.X.X 1) :
    (braidMap A.X A.X).f 1 (oddDifference A x)= -oddDifference A x := by
  have hl := congrArg (fun f : A.X ⟶ A.X ⊗ A.X => f.f 1 x) (envelopingFlip_left A)
  have hr := congrArg (fun f : A.X ⟶ A.X ⊗ A.X => f.f 1 x) (envelopingFlip_right A)
  change (braidMap A.X A.X).f 1
    ((envelopingLeftMap A A).hom.f 1 x-(envelopingRightMap A A).hom.f 1 x)=_
  rw [map_sub]
  change (braidMap A.X A.X).f 1 ((envelopingLeftMap A A).hom.f 1 x)=_ at hl
  change (braidMap A.X A.X).f 1 ((envelopingRightMap A A).hom.f 1 x)=_ at hr
  rw [hl,hr]
  change _= -((envelopingLeftMap A A).hom.f 1 x-(envelopingRightMap A A).hom.f 1 x)
  exact (neg_sub _ _).symm

theorem envelopingFlip_mulElem (A : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a : (enveloping A A).X.X i) (b : (enveloping A A).X.X j) :
    (braidMap A.X A.X).f q (mulElem (enveloping A A) i j q h a b)=
      (i*j).negOnePow • mulElem (enveloping A A) j i q (by omega)
        ((braidMap A.X A.X).f j b) ((braidMap A.X A.X).f i a) := by
  have hh := mon_hom_mulElem (envelopingFlip A).hom j i q (by omega) b a
  rw [opposite_mulElem,module_map_units,envelopingFlip_hom] at hh
  have hs := congrArg (fun v : (enveloping A A).X.X q => (i*j).negOnePow • v) hh
  simpa only [mul_comm j i,smul_smul,Int.units_mul_self,one_smul] using hs

end
end MaoLuCY

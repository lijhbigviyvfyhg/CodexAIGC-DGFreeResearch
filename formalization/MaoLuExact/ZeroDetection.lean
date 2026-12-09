import MaoLuExact.EnvelopingProjection

namespace MaoLuExact
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem zero_d_of_zero_scalar {A : DGAlgebra.Algebra R} (hA : ZeroScalar A) (x : A.X.X 0) :
    A.X.d 0 1 x=0 := by
  obtain ⟨r,rfl⟩ := hA x
  rw [map_smul,unitElem_closed,smul_zero]

theorem regularRightOperator_scalar_unit (E : DGAlgebra.Algebra R) (x : E.X.X 1) (r : R) :
    (regularRightOperator E 1 x).val.v 0 1 (by omega) (r • unitElem E)=r • x := by
  rw [map_smul,MaoLuCY.regularRightOperator_unit]

theorem multiplication_unit_enveloping (A : DGAlgebra.Algebra R) :
    (multiplication A).f 0 (unitElem (enveloping A A))=unitElem A := by
  rw [enveloping_unit_tmul]
  exact mulElem_unit_left A 0 (unitElem A)

theorem paperGenerator_scalar_faithful (R : Type) [CommRing R] (D : MaoLuDG.DGData R)
    (i : Fin 3) (r : R) (h : r • paperGenerator D i=0) : r=0 := by
  have hh := congrArg (fun x : (MaoLuExt.dgAlgebra D).X.X 1 => MaoLuDG.wordCoeff [i] x.val) h
  change MaoLuDG.wordCoeff [i] (r • MaoLuDG.gen R i)=MaoLuDG.wordCoeff [i] 0 at hh
  simpa only [map_smul,MaoLuDG.wordCoeff_gen,if_pos rfl,ite_true,map_zero,smul_eq_mul,mul_one] using hh

theorem paper_unit_faithful (R : Type) [CommRing R] (D : MaoLuDG.DGData R)
    (r : R) (h : r • unitElem (MaoLuExt.dgAlgebra D)=0) : r=0 := by
  have hh := congrArg (fun x : (MaoLuExt.dgAlgebra D).X.X 0 => MaoLuResolution.augmentation R x.val) h
  change MaoLuResolution.augmentation R (r • (unitElem (MaoLuExt.dgAlgebra D)).val)=
    MaoLuResolution.augmentation R 0 at hh
  rw [paper_unitElem_val,map_smul,map_one,map_zero] at hh
  simpa only [smul_eq_mul,mul_one] using hh

theorem paper_oddDifference_scalar_faithful (R : Type) [CommRing R] (D : MaoLuDG.DGData R)
    (i : Fin 3) (r : R)
    (h : r • oddDifference (MaoLuExt.dgAlgebra D) (paperGenerator D i)=0) : r=0 := by
  have hh := congrArg ((envelopingProjection D).f 1) h
  rw [map_smul,envelopingProjection_oddDifference,map_zero] at hh
  exact paperGenerator_scalar_faithful R D i r hh

end
end MaoLuExact

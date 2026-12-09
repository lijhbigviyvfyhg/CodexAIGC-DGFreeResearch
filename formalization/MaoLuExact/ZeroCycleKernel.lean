import MaoLuExact.ZeroDetection

namespace MaoLuExact
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra MaoLuCY
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 250000

theorem pair_zero_cycle_kernel {A : DGAlgebra.Algebra R} (c : MaurerPair A)
    (hE : ZeroScalar (enveloping A A))
    (hz : ∀ r : R, r • oddDifference A c.z=0 → r=0)
    (hu : ∀ r : R, r • unitElem A=0 → r=0)
    (v : Fin 3 → (enveloping A A).X.X 0)
    (hv : (pairCellData (envelopingMaurerPair c)).source.X.d 0 1 v=0)
    (hf : (diagonalFiniteAugmentation3 c).hom.f 0 v=0) : v=0 := by
  choose r hr using fun j : Fin 3 => hE (v j)
  have hd (j : Fin 3) : (regularModule (enveloping A A)).X.d 0 1 (v j)=0 :=
    zero_d_of_zero_scalar hE (v j)
  have hc1 := (pairSource_d (envelopingMaurerPair c) 0 v 1).symm.trans (congrFun hv 1)
  change (regularModule (enveloping A A)).X.d 0 1 (v 1)+
    (regularRightOperator (enveloping A A) 1 (oddDifference A c.z)).val.v 0 1 (by omega) (v 2)=0 at hc1
  rw [hd 1,zero_add,hr 2,regularRightOperator_scalar_unit] at hc1
  have h2 : v 2=0 := (hr 2).trans (by rw [hz (r 2) hc1,zero_smul])
  have hc0 := (pairSource_d (envelopingMaurerPair c) 0 v 0).symm.trans (congrFun hv 0)
  change (regularModule (enveloping A A)).X.d 0 1 (v 0)+
    ((regularRightOperator (enveloping A A) 1 (oddDifference A c.z)).val.v 0 1 (by omega) (v 1)+
     (regularRightOperator (enveloping A A) 1 (oddDifference A c.a)).val.v 0 1 (by omega) (v 2))=0 at hc0
  rw [hd 0,h2,map_zero,add_zero,zero_add,hr 1,regularRightOperator_scalar_unit] at hc0
  have h1 : v 1=0 := (hr 1).trans (by rw [hz (r 1) hc0,zero_smul])
  have hf0 := (diagonalFiniteAugmentation3_apply c 0 v).symm.trans hf
  rw [hr 0,map_smul,multiplication_unit_enveloping] at hf0
  have h0 : v 0=0 := (hr 0).trans (by rw [hu (r 0) hf0,zero_smul])
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

theorem triple_zero_cycle_kernel {A : DGAlgebra.Algebra R} (c : MaurerTriple A)
    (hE : ZeroScalar (enveloping A A))
    (hz : ∀ r : R, r • oddDifference A c.z=0 → r=0)
    (hu : ∀ r : R, r • unitElem A=0 → r=0)
    (v : Fin 4 → (enveloping A A).X.X 0)
    (hv : (tripleCellData (envelopingMaurerTriple c)).source.X.d 0 1 v=0)
    (hf : (diagonalFiniteAugmentation4 c).hom.f 0 v=0) : v=0 := by
  choose r hr using fun j : Fin 4 => hE (v j)
  have hd (j : Fin 4) : (regularModule (enveloping A A)).X.d 0 1 (v j)=0 :=
    zero_d_of_zero_scalar hE (v j)
  have hc2 := (tripleSource_d (envelopingMaurerTriple c) 0 v 2).symm.trans (congrFun hv 2)
  change (regularModule (enveloping A A)).X.d 0 1 (v 2)+
    (regularRightOperator (enveloping A A) 1 (oddDifference A c.z)).val.v 0 1 (by omega) (v 3)=0 at hc2
  rw [hd 2,zero_add,hr 3,regularRightOperator_scalar_unit] at hc2
  have h3 : v 3=0 := (hr 3).trans (by rw [hz (r 3) hc2,zero_smul])
  have hc1 := (tripleSource_d (envelopingMaurerTriple c) 0 v 1).symm.trans (congrFun hv 1)
  change (regularModule (enveloping A A)).X.d 0 1 (v 1)+
    ((regularRightOperator (enveloping A A) 1 (oddDifference A c.z)).val.v 0 1 (by omega) (v 2)+
     (regularRightOperator (enveloping A A) 1 (oddDifference A c.a)).val.v 0 1 (by omega) (v 3))=0 at hc1
  rw [hd 1,h3,map_zero,add_zero,zero_add,hr 2,regularRightOperator_scalar_unit] at hc1
  have h2 : v 2=0 := (hr 2).trans (by rw [hz (r 2) hc1,zero_smul])
  have hc0 := (tripleSource_d (envelopingMaurerTriple c) 0 v 0).symm.trans (congrFun hv 0)
  change (regularModule (enveloping A A)).X.d 0 1 (v 0)+
    ((regularRightOperator (enveloping A A) 1 (oddDifference A c.z)).val.v 0 1 (by omega) (v 1)+
     (regularRightOperator (enveloping A A) 1 (oddDifference A c.a)).val.v 0 1 (by omega) (v 2)+
     (regularRightOperator (enveloping A A) 1 (oddDifference A c.b)).val.v 0 1 (by omega) (v 3))=0 at hc0
  rw [hd 0,h2,h3,map_zero,map_zero,add_zero,add_zero,zero_add,hr 1,
    regularRightOperator_scalar_unit] at hc0
  have h1 : v 1=0 := (hr 1).trans (by rw [hz (r 1) hc0,zero_smul])
  have hf0 := (diagonalFiniteAugmentation4_apply c 0 v).symm.trans hf
  rw [hr 0,map_smul,multiplication_unit_enveloping] at hf0
  have h0 : v 0=0 := (hr 0).trans (by rw [hu (r 0) hf0,zero_smul])
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem diagonalAugmentation1_zero_cycle_kernel (R : Type) [CommRing R]
    (v : (diagonalCandidate1 R).X.X 0) (hv : (diagonalCandidate1 R).X.d 0 1 v=0)
    (hf : (diagonalAugmentation1 R).hom.f 0 v=0) : v=0 :=
  pair_zero_cycle_kernel (paperMaurerPair1 R)
    (enveloping_zero_scalar _ (paper_nonnegative R _) (paper_zero_scalar R _))
    (paper_oddDifference_scalar_faithful R (MaoLuDG.data1 R) 2)
    (paper_unit_faithful R (MaoLuDG.data1 R)) v hv hf

theorem diagonalAugmentation2_zero_cycle_kernel (R : Type) [CommRing R]
    (v : (diagonalCandidate2 R).X.X 0) (hv : (diagonalCandidate2 R).X.d 0 1 v=0)
    (hf : (diagonalAugmentation2 R).hom.f 0 v=0) : v=0 :=
  triple_zero_cycle_kernel (paperMaurerTriple2 R)
    (enveloping_zero_scalar _ (paper_nonnegative R _) (paper_zero_scalar R _))
    (paper_oddDifference_scalar_faithful R (MaoLuDG.data2 R) 2)
    (paper_unit_faithful R (MaoLuDG.data2 R)) v hv hf

end
end MaoLuExact

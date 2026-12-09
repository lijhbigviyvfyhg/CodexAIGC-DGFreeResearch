import MaoLuDual.OppositeTensorRules

namespace MaoLuCY
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 150000

theorem mulElem_units_left (A : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (s : ℤˣ) (a : A.X.X i) (b : A.X.X j) :
    mulElem A i j q h (s • a) b=s • mulElem A i j q h a b := by
  exact leftElem_units_left (Bimod.regular A) i j q h s a b

theorem mulElem_units_right (A : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (s : ℤˣ) (a : A.X.X i) (b : A.X.X j) :
    mulElem A i j q h a (s • b)=s • mulElem A i j q h a b := by
  exact leftElem_units_right (Bimod.regular A) i j q h s a b

theorem enveloping_mulElem_general (A : DGAlgebra.Algebra R)
    (i j k l p s m n q : ℤ) (hp : i+j=p) (hs : k+l=s)
    (hm : i+k=m) (hn : j+l=n) (h : p+s=q)
    (a : A.X.X i) (b : A.X.X j) (c : A.X.X k) (d : A.X.X l) :
    mulElem (enveloping A A) p s q h
      (tmul A.X A.X i j p hp a b) (tmul A.X A.X k l s hs c d)=
      ((j*k).negOnePow*(j*l).negOnePow) • tmul A.X A.X m n q (by omega)
        (mulElem A i k m hm a c) (mulElem A l j n (by omega) d b) := by
  obtain rfl : p=i+j := hp.symm
  obtain rfl : s=k+l := hs.symm
  obtain rfl : m=i+k := hm.symm
  obtain rfl : n=j+l := hn.symm
  exact enveloping_mulElem A A i j k l q h a b c d

theorem envelopingFlip_mul_pure (A : DGAlgebra.Algebra R)
    (i j k l q : ℤ) (h : i+j+(k+l)=q)
    (a : A.X.X i) (b : A.X.X j) (c : A.X.X k) (d : A.X.X l) :
    (braidMap A.X A.X).f q
      (mulElem (opposite (enveloping A A)) (i+j) (k+l) q h
        (tmul A.X A.X i j (i+j) rfl a b) (tmul A.X A.X k l (k+l) rfl c d))=
    mulElem (enveloping A A) (i+j) (k+l) q h
      ((braidMap A.X A.X).f (i+j) (tmul A.X A.X i j (i+j) rfl a b))
      ((braidMap A.X A.X).f (k+l) (tmul A.X A.X k l (k+l) rfl c d)) := by
  rw [opposite_mulElem,enveloping_mulElem]
  simp only [module_map_units,braidMap_tmul,smul_smul]
  rw [mulElem_units_left,mulElem_units_right]
  rw [enveloping_mulElem_general A j i l k (i+j) (k+l) (l+j) (k+i) q
    (by omega) (by omega) (by omega) (by omega) h b a d c]
  simp only [smul_smul]
  congr 1
  simp only [← Int.negOnePow_add,Int.negOnePow_eq_iff]
  exact ⟨i*l+j*k+j*l,by ring⟩

end
end MaoLuCY

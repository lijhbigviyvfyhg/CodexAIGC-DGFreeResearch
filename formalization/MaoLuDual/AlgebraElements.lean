import MaoLuBimod.EnvelopingProducts

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

@[simp] theorem mulElem_add_left (A : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a a' : A.X.X i) (b : A.X.X j) :
    mulElem A i j q h (a+a') b=mulElem A i j q h a b+mulElem A i j q h a' b := by
  exact (congrArg ((DGAlgebra.multiplication A).f q) (tmul_add_left A.X A.X i j q h a a' b)).trans
    (map_add _ _ _)

@[simp] theorem mulElem_add_right (A : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a : A.X.X i) (b b' : A.X.X j) :
    mulElem A i j q h a (b+b')=mulElem A i j q h a b+mulElem A i j q h a b' := by
  exact (congrArg ((DGAlgebra.multiplication A).f q) (tmul_add_right A.X A.X i j q h a b b')).trans
    (map_add _ _ _)

@[simp] theorem mulElem_neg_left (A : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a : A.X.X i) (b : A.X.X j) : mulElem A i j q h (-a) b= -mulElem A i j q h a b := by
  simp only [mulElem,tmul,TensorProduct.neg_tmul,map_neg]

@[simp] theorem mulElem_neg_right (A : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a : A.X.X i) (b : A.X.X j) : mulElem A i j q h a (-b)= -mulElem A i j q h a b := by
  simp only [mulElem,tmul,TensorProduct.tmul_neg,map_neg]

@[simp] theorem mulElem_sub_left (A : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a a' : A.X.X i) (b : A.X.X j) :
    mulElem A i j q h (a-a') b=mulElem A i j q h a b-mulElem A i j q h a' b := by
  simp only [sub_eq_add_neg,mulElem_add_left,mulElem_neg_left]

@[simp] theorem mulElem_sub_right (A : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a : A.X.X i) (b b' : A.X.X j) :
    mulElem A i j q h a (b-b')=mulElem A i j q h a b-mulElem A i j q h a b' := by
  simp only [sub_eq_add_neg,mulElem_add_right,mulElem_neg_right]

theorem mulElem_assoc (A : DGAlgebra.Algebra R) (i j k p s q : ℤ)
    (hp : i+j=p) (hs : j+k=s) (h : i+j+k=q)
    (a : A.X.X i) (b : A.X.X j) (c : A.X.X k) :
    mulElem A p k q (by omega) (mulElem A i j p hp a b) c =
      mulElem A i s q (by omega) a (mulElem A j k s hs b c) :=
  leftElem_assoc' (Bimod.regular A) i j k p s q hp hs h a b c

theorem mulElem_d (A : DGAlgebra.Algebra R) (i j q s : ℤ) (h : i+j=q) (hs : q+1=s)
    (a : A.X.X i) (b : A.X.X j) :
    A.X.d q s (mulElem A i j q h a b)=
      mulElem A (i+1) j s (by omega) (A.X.d i (i+1) a) b +
        i.negOnePow • mulElem A i (j+1) s (by omega) a (A.X.d j (j+1) b) := by
  have he := congrArg (fun f : (A.X ⊗ A.X).X q ⟶ A.X.X s =>
    f (tmul A.X A.X i j q h a b)) ((DGAlgebra.multiplication A).comm q s)
  change A.X.d q s (mulElem A i j q h a b)=
    (DGAlgebra.multiplication A).f s ((A.X ⊗ A.X).d q s (tmul A.X A.X i j q h a b)) at he
  rw [tmul_d A.X A.X i j q s h hs,map_add,module_map_units] at he
  exact he

theorem mon_hom_mulElem {A B : DGAlgebra.Algebra R} (f : A ⟶ B)
    (i j q : ℤ) (h : i+j=q) (a : A.X.X i) (b : A.X.X j) :
    f.hom.f q (mulElem A i j q h a b)=
      mulElem B i j q h (f.hom.f i a) (f.hom.f j b) := by
  have he := congrArg (fun g : A.X ⊗ A.X ⟶ B.X =>
    g.f q (tmul A.X A.X i j q h a b)) (IsMon_Hom.mul_hom f.hom)
  change f.hom.f q (mulElem A i j q h a b)=
    (DGAlgebra.multiplication B).f q ((f.hom ⊗ₘ f.hom).f q (tmul A.X A.X i j q h a b)) at he
  rw [tmul_map] at he
  exact he

end
end MaoLuDual

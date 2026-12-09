import MaoLuDual.AlgebraElements

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def oddDifference (A : DGAlgebra.Algebra R) (x : A.X.X 1) : (enveloping A A).X.X 1 :=
  (envelopingLeftMap A A).hom.f 1 x-(envelopingRightMap A A).hom.f 1 x

def evenDifference (A : DGAlgebra.Algebra R) (x : A.X.X 2) : (enveloping A A).X.X 2 :=
  (envelopingLeftMap A A).hom.f 2 x-(envelopingRightMap A A).hom.f 2 x

@[simp] theorem oddDifference_add (A : DGAlgebra.Algebra R) (x y : A.X.X 1) :
    oddDifference A (x+y)=oddDifference A x+oddDifference A y := by
  simp only [oddDifference,map_add]
  abel

@[simp] theorem evenDifference_add (A : DGAlgebra.Algebra R) (x y : A.X.X 2) :
    evenDifference A (x+y)=evenDifference A x+evenDifference A y := by
  simp only [evenDifference,map_add]
  abel

theorem evenDifference_zero (A : DGAlgebra.Algebra R) : evenDifference A 0=0 := by
  simp only [evenDifference,map_zero,sub_self]

theorem oddDifference_d (A : DGAlgebra.Algebra R) (x : A.X.X 1) :
    (enveloping A A).X.d 1 2 (oddDifference A x)=evenDifference A (A.X.d 1 2 x) := by
  have hl := congrArg (fun f : A.X.X 1 ⟶ (enveloping A A).X.X 2 => f x)
    ((envelopingLeftMap A A).hom.comm 1 2)
  have hr := congrArg (fun f : A.X.X 1 ⟶ (enveloping A A).X.X 2 => f x)
    ((envelopingRightMap A A).hom.comm 1 2)
  exact (map_sub _ _ _).trans (congrArg₂ (fun a b => a-b) hl hr)

theorem rightInjection_odd_product (A : DGAlgebra.Algebra R) (x y : A.X.X 1) :
    mulElem (enveloping A A) 1 1 2 (by omega)
      ((envelopingRightMap A A).hom.f 1 x) ((envelopingRightMap A A).hom.f 1 y)=
      -(envelopingRightMap A A).hom.f 2 (mulElem A 1 1 2 (by omega) y x) := by
  have he := (mon_hom_mulElem (envelopingRightMap A A) 1 1 2 (by omega) x y).symm
  have hsign : ((1:ℤ)*1).negOnePow= -1 := rfl
  simpa only [opposite_mulElem,hsign,Units.neg_smul,one_smul,map_neg] using he

theorem oddDifference_square (A : DGAlgebra.Algebra R) (x : A.X.X 1) :
    mulElem (enveloping A A) 1 1 2 (by omega) (oddDifference A x) (oddDifference A x)=
      evenDifference A (mulElem A 1 1 2 (by omega) x x) := by
  have hLL := (mon_hom_mulElem (envelopingLeftMap A A) 1 1 2 (by omega) x x).symm
  have hRR := rightInjection_odd_product A x x
  have hLR := envelopingLeftRight_tmul A A 1 1 2 (by omega) x x
  have hRL := envelopingRightLeft_tmul A A 1 1 2 (by omega) x x
  have hsign : ((1:ℤ)*1).negOnePow= -1 := rfl
  rw [hsign,Units.neg_smul,one_smul] at hRL
  unfold oddDifference evenDifference
  rw [mulElem_sub_left,mulElem_sub_right,mulElem_sub_right,hLL,hRR,hLR,hRL]
  have hc : ∀ l t r : (A.X ⊗ A.X).X 2, l-t-(-t- -r)=l-r := by
    intro l t r
    abel
  exact hc _ _ _

theorem oddDifference_symmetric_product (A : DGAlgebra.Algebra R) (x y : A.X.X 1) :
    mulElem (enveloping A A) 1 1 2 (by omega) (oddDifference A x) (oddDifference A y) +
      mulElem (enveloping A A) 1 1 2 (by omega) (oddDifference A y) (oddDifference A x)=
      evenDifference A (mulElem A 1 1 2 (by omega) x y+mulElem A 1 1 2 (by omega) y x) := by
  have he := oddDifference_square A (x+y)
  rw [oddDifference_add,mulElem_add_left,mulElem_add_right,mulElem_add_right,
    oddDifference_square,oddDifference_square] at he
  simp only [mulElem_add_left,mulElem_add_right,evenDifference_add] at he
  rw [evenDifference_add]
  apply add_left_cancel (a:=evenDifference A (mulElem A 1 1 2 (by omega) x x))
  apply add_right_cancel (b:=evenDifference A (mulElem A 1 1 2 (by omega) y y))
  convert he using 1 <;> abel

end
end MaoLuDual

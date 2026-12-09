import MaoLuBimod.Opposite
import Mathlib.CategoryTheory.Monoidal.Bimod

namespace MaoLuBimod
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def leftElem {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j q : ℤ) (h : i+j=q) (a : A.X.X i) (m : M.X.X j) : M.X.X q :=
  M.actLeft.f q (tmul A.X M.X i j q h a m)

def rightElem {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j q : ℤ) (h : i+j=q) (m : M.X.X i) (b : B.X.X j) : M.X.X q :=
  M.actRight.f q (tmul M.X B.X i j q h m b)

@[simp] theorem leftElem_units_left {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j q : ℤ) (h : i+j=q) (s : ℤˣ) (a : A.X.X i) (m : M.X.X j) :
    leftElem M i j q h (s • a) m=s • leftElem M i j q h a m := by
  simp [leftElem]

@[simp] theorem leftElem_units_right {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j q : ℤ) (h : i+j=q) (s : ℤˣ) (a : A.X.X i) (m : M.X.X j) :
    leftElem M i j q h a (s • m)=s • leftElem M i j q h a m := by
  simp [leftElem]

@[simp] theorem rightElem_units_left {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j q : ℤ) (h : i+j=q) (s : ℤˣ) (m : M.X.X i) (b : B.X.X j) :
    rightElem M i j q h (s • m) b=s • rightElem M i j q h m b := by
  simp [rightElem]

@[simp] theorem rightElem_units_right {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j q : ℤ) (h : i+j=q) (s : ℤˣ) (m : M.X.X i) (b : B.X.X j) :
    rightElem M i j q h m (s • b)=s • rightElem M i j q h m b := by
  simp [rightElem]

theorem leftElem_assoc {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j k q : ℤ) (h : i+j+k=q) (a : A.X.X i) (b : A.X.X j) (m : M.X.X k) :
    leftElem M (i+j) k q h (mulElem A i j (i+j) rfl a b) m=
      leftElem M i (j+k) q (by omega) a (leftElem M j k (j+k) rfl b m) := by
  have he := congrArg (fun f : (A.X ⊗ A.X) ⊗ M.X ⟶ M.X =>
    f.f q (tmul (A.X ⊗ A.X) M.X (i+j) k q h (tmul A.X A.X i j (i+j) rfl a b) m)) M.left_assoc
  simpa only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerRight,
    tmul_assoc_hom',tmul_whiskerLeft,leftElem,mulElem,DGAlgebra.multiplication] using he

theorem rightElem_assoc {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j k q : ℤ) (h : i+j+k=q) (m : M.X.X i) (b : B.X.X j) (c : B.X.X k) :
    rightElem M i (j+k) q (by omega) m (mulElem B j k (j+k) rfl b c)=
      rightElem M (i+j) k q h (rightElem M i j (i+j) rfl m b) c := by
  have he := congrArg (fun f : M.X ⊗ (B.X ⊗ B.X) ⟶ M.X =>
    f.f q (tmul M.X (B.X ⊗ B.X) i (j+k) q (by omega) m (tmul B.X B.X j k (j+k) rfl b c))) M.right_assoc
  simpa only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerLeft,
    tmul_assoc_inv',tmul_whiskerRight,rightElem,mulElem,DGAlgebra.multiplication] using he

theorem middleElem_assoc {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j k q : ℤ) (h : i+j+k=q) (a : A.X.X i) (m : M.X.X j) (b : B.X.X k) :
    rightElem M (i+j) k q h (leftElem M i j (i+j) rfl a m) b=
      leftElem M i (j+k) q (by omega) a (rightElem M j k (j+k) rfl m b) := by
  have he := congrArg (fun f : (A.X ⊗ M.X) ⊗ B.X ⟶ M.X =>
    f.f q (tmul (A.X ⊗ M.X) B.X (i+j) k q h (tmul A.X M.X i j (i+j) rfl a m) b)) M.middle_assoc
  simpa only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerRight,
    tmul_assoc_hom',tmul_whiskerLeft,leftElem,rightElem] using he

theorem rightElem_assoc' {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j k s p q : ℤ) (hs : i+j=s) (hp : j+k=p) (h : i+j+k=q)
    (m : M.X.X i) (b : B.X.X j) (c : B.X.X k) :
    rightElem M i p q (by omega) m (mulElem B j k p hp b c)=
      rightElem M s k q (by omega) (rightElem M i j s hs m b) c := by
  have es : s=i+j := hs.symm
  have ep : p=j+k := hp.symm
  cases es
  cases ep
  exact rightElem_assoc M i j k q h m b c

theorem leftElem_assoc' {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j k p s q : ℤ) (hp : i+j=p) (hs : j+k=s) (h : i+j+k=q)
    (a : A.X.X i) (b : A.X.X j) (m : M.X.X k) :
    leftElem M p k q (by omega) (mulElem A i j p hp a b) m=
      leftElem M i s q (by omega) a (leftElem M j k s hs b m) := by
  have ep : p=i+j := hp.symm
  have es : s=j+k := hs.symm
  cases ep
  cases es
  exact leftElem_assoc M i j k q h a b m

theorem middleElem_assoc' {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j k p s q : ℤ) (hp : i+j=p) (hs : j+k=s) (h : i+j+k=q)
    (a : A.X.X i) (m : M.X.X j) (b : B.X.X k) :
    rightElem M p k q (by omega) (leftElem M i j p hp a m) b=
      leftElem M i s q (by omega) a (rightElem M j k s hs m b) := by
  have ep : p=i+j := hp.symm
  have es : s=j+k := hs.symm
  cases ep
  cases es
  exact middleElem_assoc M i j k q h a m b

end
end MaoLuBimod

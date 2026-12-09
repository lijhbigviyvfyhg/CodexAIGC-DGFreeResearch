import MaoLuBimod.BimoduleElements

namespace MaoLuBimod
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem tensorμ_tmul (K L N P : DGAlgebra.Complex R)
    (i j k l q : ℤ) (h : i+j+(k+l)=q)
    (a : K.X i) (b : L.X j) (c : N.X k) (d : P.X l) :
    (tensorμ K L N P).f q
      (tmul (K ⊗ L) (N ⊗ P) (i+j) (k+l) q h
        (tmul K L i j (i+j) rfl a b) (tmul N P k l (k+l) rfl c d))=
      (j*k).negOnePow • tmul (K ⊗ N) (L ⊗ P) (i+k) (j+l) q (by omega)
        (tmul K N i k (i+k) rfl a c) (tmul L P j l (j+l) rfl b d) := by
  simp only [tensorμ,HomologicalComplex.comp_f,ModuleCat.comp_apply,
    tmul_assoc_hom',tmul_assoc_inv',tmul_whiskerLeft,tmul_whiskerRight,
    complex_braiding_hom,braidMap_tmul,module_map_units,tmul_units_left,tmul_units_right]

theorem tensor_mulElem (A B : DGAlgebra.Algebra R)
    (i j k l q : ℤ) (h : i+j+(k+l)=q)
    (a : A.X.X i) (b : B.X.X j) (c : A.X.X k) (d : B.X.X l) :
    mulElem (A ⊗ B) (i+j) (k+l) q h
      (tmul A.X B.X i j (i+j) rfl a b) (tmul A.X B.X k l (k+l) rfl c d)=
      (j*k).negOnePow • tmul A.X B.X (i+k) (j+l) q (by omega)
        (mulElem A i k (i+k) rfl a c) (mulElem B j l (j+l) rfl b d) := by
  change (μ[(A ⊗ B).X]).f q
    (tmul (A.X ⊗ B.X) (A.X ⊗ B.X) (i+j) (k+l) q h
      (tmul A.X B.X i j (i+j) rfl a b) (tmul A.X B.X k l (k+l) rfl c d))=_
  rw [Mon_.tensorObj_mul]
  change (μ[A.X] ⊗ₘ μ[B.X]).f q ((tensorμ A.X B.X A.X B.X).f q _)=_
  rw [tensorμ_tmul,module_map_units,tmul_map]
  rfl

theorem enveloping_mulElem (A B : DGAlgebra.Algebra R)
    (i j k l q : ℤ) (h : i+j+(k+l)=q)
    (a : A.X.X i) (b : B.X.X j) (c : A.X.X k) (d : B.X.X l) :
    mulElem (enveloping A B) (i+j) (k+l) q h
      (tmul A.X B.X i j (i+j) rfl a b) (tmul A.X B.X k l (k+l) rfl c d)=
      ((j*k).negOnePow*(j*l).negOnePow) • tmul A.X B.X (i+k) (j+l) q (by omega)
        (mulElem A i k (i+k) rfl a c) (mulElem B l j (j+l) (by omega) d b) := by
  have he := tensor_mulElem A (opposite B) i j k l q h a b c d
  simpa only [opposite_X,opposite_mulElem,tmul_units_right,smul_smul] using he

theorem enveloping_mulElem_op (A B : DGAlgebra.Algebra R)
    (i j k l q : ℤ) (h : i+j+(k+l)=q)
    (a : A.X.X i) (b : B.X.X j) (c : A.X.X k) (d : B.X.X l) :
    mulElem (enveloping A B) (i+j) (k+l) q h
      (tmul A.X B.X i j (i+j) rfl a b) (tmul A.X B.X k l (k+l) rfl c d)=
      (j*k).negOnePow • tmul A.X B.X (i+k) (j+l) q (by omega)
        (mulElem A i k (i+k) rfl a c) (mulElem (opposite B) j l (j+l) rfl b d) :=
  tensor_mulElem A (opposite B) i j k l q h a b c d

end
end MaoLuBimod

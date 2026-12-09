import MaoLuDual.DiagonalAugmentation

namespace MaoLuDual
open CategoryTheory HomologicalComplex MaoLuBimod DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem cochain_postcomp_zero_apply {E : DGAlgebra.Algebra R} {N : LeftModule E}
    (γ : aLinearCochains (regularModule E) (regularModule E) 1)
    (f : regularModule E ⟶ N) (hf : γ.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0)
    (p q : ℤ) (h : p+1=q) (v : E.X.X p) : f.hom.f q (γ.val.v p q h v)=0 := by
  have he := Cochain.congr_v hf p q h
  rw [Cochain.comp_v _ _ (add_zero 1) p q q h (by omega)] at he
  exact congrArg (fun g : E.X.X p ⟶ N.X.X q => g v) he

theorem vectorPerturbation3_eval_postcomp_zero {E : DGAlgebra.Algebra R} {N : LeftModule E}
    (z a : aLinearCochains (regularModule E) (regularModule E) 1)
    (f : regularModule E ⟶ N)
    (hz : z.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0)
    (ha : a.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0) :
    (vectorPerturbation3 E z a).val.comp
      (Cochain.ofHom (regularVectorEval E 3 0 ≫ f).hom) (add_zero 1)=0 := by
  apply Cochain.ext
  intro p q h
  rw [Cochain.comp_v _ _ (add_zero 1) p q q h (by omega)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change f.hom.f q ((vectorPerturbation3 E z a).val.v p q h v 0)=0
  rw [vectorPerturbation3_v]
  change f.hom.f q (z.val.v p q h (v 1)+a.val.v p q h (v 2))=0
  rw [map_add,cochain_postcomp_zero_apply z f hz p q h (v 1),
    cochain_postcomp_zero_apply a f ha p q h (v 2),add_zero]

theorem vectorPerturbation4_eval_postcomp_zero {E : DGAlgebra.Algebra R} {N : LeftModule E}
    (z a b : aLinearCochains (regularModule E) (regularModule E) 1)
    (f : regularModule E ⟶ N)
    (hz : z.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0)
    (ha : a.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0)
    (hb : b.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0) :
    (vectorPerturbation4 E z a b).val.comp
      (Cochain.ofHom (regularVectorEval E 4 0 ≫ f).hom) (add_zero 1)=0 := by
  apply Cochain.ext
  intro p q h
  rw [Cochain.comp_v _ _ (add_zero 1) p q q h (by omega)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change f.hom.f q ((vectorPerturbation4 E z a b).val.v p q h v 0)=0
  rw [vectorPerturbation4_v]
  change f.hom.f q (z.val.v p q h (v 1)+a.val.v p q h (v 2)+b.val.v p q h (v 3))=0
  rw [map_add,map_add,cochain_postcomp_zero_apply z f hz p q h (v 1),
    cochain_postcomp_zero_apply a f ha p q h (v 2),cochain_postcomp_zero_apply b f hb p q h (v 3),
    add_zero,add_zero]

def diagonalFiniteAugmentation3 {A : DGAlgebra.Algebra R} (c : MaurerPair A) :
    finiteTwisted3 (operatorMaurerPair (envelopingMaurerPair c)) ⟶ diagonal A :=
  twistMapOut _ _ (vectorPerturbation3_MC (operatorMaurerPair (envelopingMaurerPair c)))
    (regularVectorEval (enveloping A A) 3 0 ≫ diagonalGeneratorMap A)
    (vectorPerturbation3_eval_postcomp_zero _ _ _
      (regularRightOperator_postcomp_zero (diagonalGeneratorMap A) 1 (oddDifference A c.z)
        (diagonalGenerator_oddDifference A c.z))
      (regularRightOperator_postcomp_zero (diagonalGeneratorMap A) 1 (oddDifference A c.a)
        (diagonalGenerator_oddDifference A c.a)))

def diagonalFiniteAugmentation4 {A : DGAlgebra.Algebra R} (c : MaurerTriple A) :
    finiteTwisted4 (operatorMaurerTriple (envelopingMaurerTriple c)) ⟶ diagonal A :=
  twistMapOut _ _ (vectorPerturbation4_MC (operatorMaurerTriple (envelopingMaurerTriple c)))
    (regularVectorEval (enveloping A A) 4 0 ≫ diagonalGeneratorMap A)
    (vectorPerturbation4_eval_postcomp_zero _ _ _ _
      (regularRightOperator_postcomp_zero (diagonalGeneratorMap A) 1 (oddDifference A c.z)
        (diagonalGenerator_oddDifference A c.z))
      (regularRightOperator_postcomp_zero (diagonalGeneratorMap A) 1 (oddDifference A c.a)
        (diagonalGenerator_oddDifference A c.a))
      (regularRightOperator_postcomp_zero (diagonalGeneratorMap A) 1 (oddDifference A c.b)
        (diagonalGenerator_oddDifference A c.b)))

theorem diagonalFiniteAugmentation3_apply {A : DGAlgebra.Algebra R} (c : MaurerPair A)
    (p : ℤ) (v : Fin 3 → (enveloping A A).X.X p) :
    (diagonalFiniteAugmentation3 c).hom.f p v=(multiplication A).f p (v 0) := by
  change (diagonalGeneratorMap A).hom.f p (v 0)=_
  rw [diagonalGeneratorMap_hom]
  rfl

theorem diagonalFiniteAugmentation4_apply {A : DGAlgebra.Algebra R} (c : MaurerTriple A)
    (p : ℤ) (v : Fin 4 → (enveloping A A).X.X p) :
    (diagonalFiniteAugmentation4 c).hom.f p v=(multiplication A).f p (v 0) := by
  change (diagonalGeneratorMap A).hom.f p (v 0)=_
  rw [diagonalGeneratorMap_hom]
  rfl

def diagonalAugmentation1 (R : Type) [CommRing R] :
    diagonalCandidate1 R ⟶ diagonal (MaoLuExt.dgAlgebra (MaoLuDG.data1 R)) :=
  diagonalFiniteAugmentation3 (paperMaurerPair1 R)

def diagonalAugmentation2 (R : Type) [CommRing R] :
    diagonalCandidate2 R ⟶ diagonal (MaoLuExt.dgAlgebra (MaoLuDG.data2 R)) :=
  diagonalFiniteAugmentation4 (paperMaurerTriple2 R)

end
end MaoLuDual

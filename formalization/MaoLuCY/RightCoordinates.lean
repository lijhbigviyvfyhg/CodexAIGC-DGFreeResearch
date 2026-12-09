import MaoLuCY.FlipElements
import MaoLuCY.HomCoordinates
import MaoLuDual.HomRightFunctor

namespace MaoLuCY
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 200000

theorem envelopingRight_elem (A : DGAlgebra.Algebra R) (M : LeftModule (enveloping A A))
    (p i q : ℤ) (h : p+i=q) (v : M.X.X p) (b : (enveloping A A).X.X i) :
    rightElem ((envelopingRightFunctor A).obj M) p i q h v b=
      (p*i).negOnePow • homogeneousAction M i p q (by omega)
        ((braidMap A.X A.X).f i b) v := by
  change (leftAsRightAction ((restrictScalars (envelopingFlip A).hom).obj M)).f q
    (tmul M.X (enveloping A A).X p i q h v b)=_
  have ht := leftAsRight_tmul ((restrictScalars (envelopingFlip A).hom).obj M) p i q h v b
  refine ht.trans ?_
  change (p*i).negOnePow •
    (actionMap M).f q (((envelopingFlip A).hom.hom ▷ M.X).f q
      (tmul (enveloping A A).X M.X i p q (by omega) b v))=_
  have hw := tmul_whiskerRight (envelopingFlip A).hom.hom M.X i p q (by omega) b v
  exact congrArg (fun w : ((enveloping A A).X ⊗ M.X).X q =>
    (p*i).negOnePow • (actionMap M).f q w) hw

theorem finiteHom_right_evaluate {E : DGAlgebra.Algebra R} {n : ℕ}
    (S : FiniteCellData E n) (p i q : ℤ) (h : p+i=q)
    (f : aLinearCochains S.source (regularModule E) p) (b : E.X.X i) (j : Fin n) :
    S.evaluateBasis (regularModule E) q
        (rightElem (homRightModule (Bimod.regular E) S.source) p i q h f b) j=
      mulElem E p i q h (S.evaluateBasis (regularModule E) p f j) b := by
  have he : rightElem (homRightModule (Bimod.regular E) S.source) p i q h f b=
      (p*i).negOnePow • moduleCochainComp (k:=q) f (regularRightOperator E i b) h := by
    change (leftAsRightAction (homOpGradedAction (Bimod.regular E) S.source).toModule).f q
      (tmul (moduleHomComplex S.source (regularModule E)) E.X p i q h f b)=_
    have ht := leftAsRight_tmul (homOpGradedAction (Bimod.regular E) S.source).toModule p i q h f b
    refine ht.trans ?_
    change (p*i).negOnePow •
      (actionMap (homOpGradedAction (Bimod.regular E) S.source).toModule).f q
        (tmul E.X (moduleHomComplex S.source (regularModule E)) i p q (by omega) b f)=_
    exact congrArg (fun t : aLinearCochains S.source (regularModule E) q =>
      (p*i).negOnePow • t)
      (homOpGradedAction_tmul (Bimod.regular E) S.source i p q (by omega) b f)
  rw [he]
  change (((p*i).negOnePow •
    (f.val.comp (n₁₂:=q) (regularRightOperator E i b).val h)).v 0 q (zero_add q))
      (regularVectorBasis E n j)=_
  rw [Cochain.units_smul_v,Cochain.comp_v _ _ h 0 p q (zero_add p) h]
  change (p*i).negOnePow • ((regularRightOperator E i b).val.v p q h
    (f.val.v 0 p (zero_add p) (regularVectorBasis E n j)))=_
  rw [regularRightOperator_v,smul_smul,mul_comm i p,Int.units_mul_self,one_smul]
  rfl

end
end MaoLuCY

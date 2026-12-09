import MaoLuKoszulFunctors.HomotopyFunctor

namespace MaoLuKoszulFunctors
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex MaoLuBimod MaoLuDual DGAlgebra
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def leftOppositeRight (P : LeftModule A) : RightModule (opposite A) :=
  leftAsRight ((restrictScalars (oppositeInvolution A).hom).obj P)

theorem leftOppositeRight_action (P : LeftModule A) :
    (leftOppositeRight P).actRight = braidMap P.X A.X ≫ actionMap P := by
  change (β_ P.X A.X).hom ≫
    ((𝟙 A.X ▷ P.X) ≫ actionMap P) = _
  simp only [id_whiskerRight,Category.id_comp]
  rfl

theorem leftOppositeRight_tmul (M : Bimod A B) (i j q : ℤ)
    (h : i+j=q) (m : M.X.X i) (a : A.X.X j) :
    (leftOppositeRight (leftUnderlying M)).actRight.f q
      (tmul M.X A.X i j q h m a) =
        (i*j).negOnePow • leftElem M j i q (by omega) a m := by
  rw [leftOppositeRight_action]
  change (actionMap (leftUnderlying M)).f q
    ((braidMap M.X A.X).f q (tmul M.X A.X i j q h m a)) = _
  rw [braidMap_tmul,module_map_units]
  rfl

theorem oppositeBimodule_middle (M : Bimod A B) :
    rightAsLeftAction M ▷ A.X ≫ (leftOppositeRight (leftUnderlying M)).actRight =
      (α_ B.X M.X A.X).hom ≫ B.X ◁ (leftOppositeRight (leftUnderlying M)).actRight ≫
        rightAsLeftAction M := by
  rw [leftOppositeRight_action]
  change rightAsLeftAction M ▷ A.X ≫ (braidMap M.X A.X ≫ M.actLeft) =
    (α_ B.X M.X A.X).hom ≫ B.X ◁ (braidMap M.X A.X ≫ M.actLeft) ≫
      rightAsLeftAction M
  apply tensor3_hom_ext
  intro i j k q h b m a
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,
    tmul_whiskerRight,tmul_assoc_hom',tmul_whiskerLeft,
    rightAsLeft_tmul,braidMap_tmul,tmul_units_left,tmul_units_right,
    module_map_units,smul_smul]
  change ((i*j).negOnePow * ((i+j)*k).negOnePow) •
      leftElem M k (i+j) q (by omega) a (rightElem M j i (i+j) (by omega) m b) =
    ((j*k).negOnePow * (i*(j+k)).negOnePow) •
      rightElem M (j+k) i q (by omega) (leftElem M k j (j+k) (by omega) a m) b
  have hs : (i*j).negOnePow * ((i+j)*k).negOnePow =
      (j*k).negOnePow * (i*(j+k)).negOnePow := by
    rw [← Int.negOnePow_add,← Int.negOnePow_add]
    congr 1
    ring
  rw [hs]
  congr 1
  exact (middleElem_assoc' M k j i (j+k) (i+j) q (by omega) (by omega)
    (by omega) a m b).symm

/-- Reverse both sides using the actual Koszul signs; the underlying complex is
unchanged and both actions are retained. -/
def oppositeBimodule (M : Bimod A B) : Bimod (opposite B) (opposite A) where
  X := M.X
  actLeft := rightAsLeftAction M
  one_actLeft := rightAsLeft_unit M
  left_assoc := rightAsLeft_assoc M
  actRight := (leftOppositeRight (leftUnderlying M)).actRight
  actRight_one := (leftOppositeRight (leftUnderlying M)).actRight_one
  right_assoc := (leftOppositeRight (leftUnderlying M)).right_assoc
  middle_assoc := oppositeBimodule_middle M

def oppositeBimodule_leftIso (M : Bimod A B) :
    leftUnderlying (oppositeBimodule M) ≅ rightAsLeft M := Iso.refl _

end
end MaoLuKoszulFunctors

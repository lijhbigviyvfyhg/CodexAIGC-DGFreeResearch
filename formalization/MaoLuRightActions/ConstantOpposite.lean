import MaoLuCentralBimod.Fold

namespace MaoLuRightActions
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuCentralBimod
open scoped Mon_Class
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem constant_braid_multiplication :
    (braidMap (constantAlgebra (R := R) S).X (constantAlgebra S).X) ≫
      multiplication (constantAlgebra S)=multiplication (constantAlgebra S) := by
  apply tensor_hom_ext
  intro i j q h a b
  change (multiplication (constantAlgebra S)).f q
    ((braidMap (constantAlgebra S).X (constantAlgebra S).X).f q
      (tmul (constantAlgebra S).X (constantAlgebra S).X i j q h a b))=_
  rw [braidMap_tmul]
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j
      have hq : q=0 := by omega
      cases hq
      simp only [zero_mul,Int.negOnePow_zero,one_smul]
      change mulElem (constantAlgebra S) 0 0 0 rfl b a=mulElem (constantAlgebra S) 0 0 0 rfl a b
      apply Subtype.ext
      simp only [constant_mulElem_val]
      exact mul_comm _ _
    · have hb : b=0 := zeroPiece_eq_zero S j hj b
      subst b
      simp
  · have ha : a=0 := zeroPiece_eq_zero S i hi a
    subst a
    simp

/-- The identity complex map respects the signed opposite product of a
commutative algebra concentrated in degree zero. -/
def constantOppositeIso : opposite (constantAlgebra (R := R) S) ≅ constantAlgebra S :=
  Mon_.mkIso (Iso.refl _) (by
    change η[(opposite (constantAlgebra (R := R) S)).X] ≫ 𝟙 _=η[(constantAlgebra S).X]
    rw [opposite_one,Category.comp_id]) (by
    change multiplication (opposite (constantAlgebra (R := R) S)) ≫ 𝟙 _=
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ multiplication (constantAlgebra S)
    simp only [opposite_mul,Category.comp_id,tensorHom_id,id_whiskerRight,Category.id_comp]
    exact constant_braid_multiplication (R := R) (S := S))

end
end MaoLuRightActions

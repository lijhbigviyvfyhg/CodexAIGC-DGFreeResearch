import MaoLuExt.HomBasis

namespace MaoLuExt
open MaoLuDG MaoLuResolution CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

def trivialZeroEquiv (R : Type) [CommRing R] : trivialPiece R 0 ≃ₗ[R] R :=
  LinearEquiv.ofBijective (trivialPiece R 0).subtype
    ⟨Subtype.val_injective,fun r => ⟨⟨r,by simp [trivialPiece]⟩,rfl⟩⟩

def trivialTupleEquiv (R : Type) [CommRing R] (n : ℕ) :
    (Fin n → trivialPiece R 0) ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.piCongrRight (fun _ => trivialZeroEquiv R)

theorem trivialHom_eq_zero (S : FiniteSemiFree D n) {q : ℤ} (hq : q≠0)
    (f : aLinearCochains (vectorModule S) (trivialModule D) q) : f=0 := by
  apply (homBasisEquiv S (trivialModule D) q).injective
  funext j
  apply Subtype.ext
  exact (evaluateBasis S (trivialModule D) q f j).property hq

theorem trivialHom_d_zero (S : FiniteSemiFree D n) (p q : ℤ) :
    (moduleHomComplex (vectorModule S) (trivialModule D)).d p q=0 := by
  by_cases hp : p=0
  · subst p
    by_cases hq : q=0
    · subst q; exact (moduleHomComplex _ _).shape 0 0 (by simp)
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      exact trivialHom_eq_zero S hq _
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rw [trivialHom_eq_zero S hp f,map_zero]
    rfl

def homPieceComparison (S : FiniteSemiFree D n) (q : ℤ) :
    aLinearCochains (vectorModule S) (trivialModule D) q ≃ₗ[R] homPiece R n q := by
  by_cases hq : q=0
  · subst q
    exact ((homBasisEquiv S (trivialModule D) 0).trans (trivialTupleEquiv R n)).trans homZeroEquiv.symm
  · haveI : Subsingleton (aLinearCochains (vectorModule S) (trivialModule D) q) :=
      ⟨fun f g => (trivialHom_eq_zero S hq f).trans (trivialHom_eq_zero S hq g).symm⟩
    haveI : Subsingleton (homPiece R n q) := by
      rw [homPiece_ne_zero hq]
      infer_instance
    exact LinearEquiv.ofSubsingleton (R:=R) _ _

theorem paperHom_d1_zero (p q : ℤ) : (homComplex1 R).d p q=0 := by
  by_cases h : p+1=q
  · subst q
    simp only [homComplex1,CochainComplex.of_d,homD1_zero (R:=R) p]
    rfl
  · exact (homComplex1 R).shape p q h
theorem paperHom_d2_zero (p q : ℤ) : (homComplex2 R).d p q=0 := by
  by_cases h : p+1=q
  · subst q
    simp only [homComplex2,CochainComplex.of_d,homD2_zero (R:=R) p]
    rfl
  · exact (homComplex2 R).shape p q h

/-- An isomorphism of actual integer complexes, including their differentials. -/
def homComplexComparison1 (R : Type) [CommRing R] :
    moduleHomComplex (vectorModule (semiFree1 R)) (trivialModule (data1 R)) ≅ homComplex1 R :=
  HomologicalComplex.Hom.isoOfComponents (fun q => (homPieceComparison (semiFree1 R) q).toModuleIso)
    (by intro p q _; rw [trivialHom_d_zero,paperHom_d1_zero]; simp)

def homComplexComparison2 (R : Type) [CommRing R] :
    moduleHomComplex (vectorModule (semiFree2 R)) (trivialModule (data2 R)) ≅ homComplex2 R :=
  HomologicalComplex.Hom.isoOfComponents (fun q => (homPieceComparison (semiFree2 R) q).toModuleIso)
    (by intro p q _; rw [trivialHom_d_zero,paperHom_d2_zero]; simp)

theorem end_negative_zero (S : FiniteSemiFree D n) {q : ℤ} (hq : q<0)
    (f : aLinearCochains (vectorModule S) (vectorModule S) q) : f=0 := by
  apply (homBasisEquiv S (vectorModule S) q).injective
  funext j
  apply Subtype.ext
  exact zVector_negative hq (evaluateBasis S (vectorModule S) q f j).property

end
end MaoLuExt

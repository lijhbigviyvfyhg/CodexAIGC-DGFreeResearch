import MaoLuResolution.SignedHom

namespace MaoLuResolution
open CategoryTheory
noncomputable section

instance augHomAddCommGroup (R : Type) [CommRing R] (n : ℕ) : AddCommGroup (augHom R n) :=
  (augHom R n).addCommGroup
instance augHomModule (R : Type) [CommRing R] (n : ℕ) : Module R (augHom R n) :=
  (augHom R n).module
instance homPieceAddCommGroup (R : Type) [CommRing R] (n : ℕ) (j : ℤ) : AddCommGroup (homPiece R n j) :=
  (homPiece R n j).addCommGroup
instance homPieceModule (R : Type) [CommRing R] (n : ℕ) (j : ℤ) : Module R (homPiece R n j) :=
  (homPiece R n j).module

def homComplex1 (R : Type) [CommRing R] : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.of (fun j : ℤ => ModuleCat.of R (homPiece R 3 j))
    (fun j => ModuleCat.ofHom (homD1 (R:=R) j)) (by
      intro j
      dsimp only
      rw [homD1_zero (R:=R) j,homD1_zero (R:=R) (j+1)]
      rfl)
def homComplex2 (R : Type) [CommRing R] : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.of (fun j : ℤ => ModuleCat.of R (homPiece R 4 j))
    (fun j => ModuleCat.ofHom (homD2 (R:=R) j)) (by
      intro j
      dsimp only
      rw [homD2_zero (R:=R) j,homD2_zero (R:=R) (j+1)]
      rfl)

end
end MaoLuResolution

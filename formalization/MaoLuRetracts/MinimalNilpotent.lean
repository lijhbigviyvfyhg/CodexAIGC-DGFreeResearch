import MaoLuRetracts.CoefficientIdeals

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S]
variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))

def componentEndRingHom (i : ℤ) : End K →+* Module.End S (K.X i) where
  toFun f := (f.f i).hom
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def EndCoefficientsIn (f : End K) (I : Ideal S) : Prop :=
  ∀ i, CoefficientsIn (b i) (f.f i).hom I

theorem end_nilpotent_of_coefficients (f : End K) (I : Ideal S)
    (hf : EndCoefficientsIn K rank b f I) (n : ℕ) (hI : I^n=⊥) : f^n=0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  have h := linear_nilpotent_of_coefficients (b i) ((f.f i).hom) I (hf i) n hI
  exact ((componentEndRingHom K i).map_pow f n).trans h

/-- Null homotopies on a minimal complex have every coefficient in the actual ideal. -/
theorem nullHomotopy_coefficients (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (f : End K) (h : Homotopy f 0) : EndCoefficientsIn K rank b f I := by
  intro i x l
  have hi := h.comm i
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel i (i+1) from rfl),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (i-1) i from by change i-1+1=i; omega)] at hi
  have he := congrArg (fun z : K.X i⟶K.X i => z x) hi
  change f.f i x=(h.hom (i+1) i) (K.d i (i+1) x)+K.d (i-1) i (h.hom i (i-1) x)+0 at he
  change basisCoordinate (b i) l (f.f i x) ∈ I
  rw [he,map_add,map_add,map_zero,add_zero]
  exact I.add_mem
    (coefficientsIn_linear_comp (b (i+1)) (b i) (h.hom (i+1) i).hom I
      (fun j => hmin i (i+1) x j) l)
    (hmin (i-1) i (h.hom i (i-1) x) l)

theorem nullHomotopy_nilpotent (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (n : ℕ) (hI : I^n=⊥) (f : End K) (h : Homotopy f 0) : f^n=0 :=
  end_nilpotent_of_coefficients K rank b f I (nullHomotopy_coefficients K rank b I hmin f h) n hI

end
end MaoLuRetracts

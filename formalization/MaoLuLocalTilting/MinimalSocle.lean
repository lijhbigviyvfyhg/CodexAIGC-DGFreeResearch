import MaoLuLocalTilting.ExtremeMap

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Module
noncomputable section
variable {S : Type} [CommRing S]

section Coordinate
variable {ι M : Type} [Fintype ι] [AddCommGroup M] [Module S M]

def basisCoordinate (b : Basis ι S M) (i : ι) : M →ₗ[S] S :=
  (LinearMap.proj i).comp b.equivFun.toLinearMap

@[simp] theorem basisCoordinate_basis [DecidableEq ι] (b : Basis ι S M) (i j : ι) :
    basisCoordinate b i (b j) = if j=i then 1 else 0 := by
  simp [basisCoordinate,eq_comm]

theorem basisCoordinate_ext (b : Basis ι S M) {x y : M}
    (h : ∀ i, basisCoordinate b i x = basisCoordinate b i y) : x=y :=
  b.equivFun.injective (funext h)

end Coordinate

variable (K : CochainComplex (ModuleCat S) ℤ) (rank : ℤ → ℕ)
  (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))

def IsMinimalOverIdeal (I : Ideal S) : Prop :=
  ∀ (i j : ℤ) (x : K.X i) (l : Fin (rank j)), basisCoordinate (b j) l (K.d i j x) ∈ I

def socleComponentMap (p q : ℤ) (ip : Fin (rank p)) (iq : Fin (rank q)) (c : S) : K.X q ⟶ K.X p :=
  ModuleCat.ofHom ((basisCoordinate (b q) iq).smulRight (c • b p ip))

@[simp] theorem socleComponentMap_apply (p q : ℤ) (ip : Fin (rank p)) (iq : Fin (rank q))
    (c : S) (x : K.X q) :
    socleComponentMap K rank b p q ip iq c x = basisCoordinate (b q) iq x • (c • b p ip) := rfl

theorem socleComponentMap_ne_zero (p q : ℤ) (ip : Fin (rank p)) (iq : Fin (rank q))
    (c : S) (hc : c ≠ 0) : socleComponentMap K rank b p q ip iq c ≠ 0 := by
  intro h
  have he : basisCoordinate (b p) ip (socleComponentMap K rank b p q ip iq c (b q iq)) = c := by
    simp [map_smul]
  have hz := congrArg (fun f : K.X q ⟶ K.X p => basisCoordinate (b p) ip (f (b q iq))) h
  exact hc (he.symm.trans (hz.trans (by simp)))

theorem socleComponentMap_d_comp (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (p q : ℤ) (ip : Fin (rank p)) (iq : Fin (rank q)) (c : S)
    (hc : ∀ a ∈ I, c*a=0) (i : ℤ) : K.d i q ≫ socleComponentMap K rank b p q ip iq c = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change basisCoordinate (b q) iq (K.d i q x) • (c • b p ip) = 0
  have ha : basisCoordinate (b q) iq (K.d i q x) * c = 0 := by
    rw [mul_comm]
    exact hc _ (hmin i q x iq)
  rw [smul_smul,ha,zero_smul]

theorem socleComponentMap_comp_d (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (p q : ℤ) (ip : Fin (rank p)) (iq : Fin (rank q)) (c : S)
    (hc : ∀ a ∈ I, c*a=0) (j : ℤ) : socleComponentMap K rank b p q ip iq c ≫ K.d p j = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (K.d p j).hom (socleComponentMap K rank b p q ip iq c x) = 0
  apply basisCoordinate_ext (b j)
  intro l
  have ha : c * basisCoordinate (b j) l (K.d p j (b p ip)) = 0 := hc _ (hmin p j (b p ip) l)
  change basisCoordinate (b j) l ((K.d p j).hom (basisCoordinate (b q) iq x • (c • b p ip))) =
    basisCoordinate (b j) l 0
  simp only [(K.d p j).hom.map_smul,(basisCoordinate (b j) l).map_smul,
    smul_eq_mul,ha,mul_zero,map_zero]

end
end MaoLuLocalTilting

import MaoLuKoszulPerfect.HomogeneousLinearity

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- Homogeneous contravariant composition has the genuine Koszul opposite sign. -/
theorem homogeneousPrecomp_comp (M : Bimod A B) {N N' N'' : LeftModule A} {n m k : ℤ}
    (f : aLinearCochains N N' n) (g : aLinearCochains N' N'' m) (h : n+m=k) :
    homOpPrecompHomogeneous M (moduleCochainComp f g h) =
      (n*m).negOnePow • moduleCochainComp (homOpPrecompHomogeneous M g)
        (homOpPrecompHomogeneous M f) (by omega) := by
  apply Subtype.ext
  change moduleHomPrecompHomogeneous (moduleCochainComp f g h) (leftUnderlying M) =
    (n*m).negOnePow • ((homOpPrecompHomogeneous M g).val.comp
      (homOpPrecompHomogeneous M f).val (by omega))
  apply Cochain.ext
  intro j q hjq
  rw [Cochain.units_smul_v,Cochain.comp_v _ _ (by omega) j (j+m) q rfl (by omega)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (k*j).negOnePow • moduleCochainComp (moduleCochainComp f g h) z (by omega) =
    (n*m).negOnePow • ((n*(j+m)).negOnePow •
      moduleCochainComp f ((m*j).negOnePow • moduleCochainComp g z (by omega)) (by omega))
  rw [moduleCochainComp_units_smul_right,smul_smul,smul_smul]
  have ha := moduleCochainComp_assoc (nm := k) (ml := j+m) (nml := q)
    f g z h (by omega) (by omega)
  rw [ha]
  have hs : (n*m).negOnePow * (n*(j+m)).negOnePow * (m*j).negOnePow = (k*j).negOnePow := by
    rw [← Int.negOnePow_add,← Int.negOnePow_add,
      show n*m+n*(j+m)+m*j=k*j+(n*m+n*m) by rw [← h]; ring,
      Int.negOnePow_add,Int.negOnePow_add,Int.units_mul_self,mul_one]
  rw [hs]

end
end MaoLuKoszulPerfect

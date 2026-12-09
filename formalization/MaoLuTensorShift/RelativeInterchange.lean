import MaoLuExactModels

namespace MaoLuTensorShift
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem relativeTensorCochain_interchange {M M' : RightModule A} {N N' : LeftModule A}
    {n m k : ℤ} (f : rightLinearCochains M M' n) (g : aLinearCochains N N' m) (h : n+m=k) :
    (relativeTensorRightCochain f N).comp (relativeTensorLeftCochain M' g) h=
      (m*n).negOnePow • (relativeTensorLeftCochain M g).comp (relativeTensorRightCochain f N') (by omega) := by
  apply relativeTensorCochain_hom_ext M N
  rw [Cochain.comp_units_smul]
  rw [←Cochain.comp_assoc _ _ _ (zero_add n) h (by omega),relativeTensorπ_rightCochain,
    Cochain.comp_assoc _ _ _ (add_zero n) (zero_add m) (by omega),relativeTensorπ_leftCochain,
    ←Cochain.comp_assoc _ _ _ h (add_zero m) (by omega)]
  erw [tensorCochain_interchange f.val g.val h,Cochain.units_smul_comp]
  congr 1
  rw [←Cochain.comp_assoc _ _ _ (zero_add m) (show m+n=k by omega) (by omega),relativeTensorπ_leftCochain,
    Cochain.comp_assoc _ _ _ (add_zero m) (zero_add n) (by omega),relativeTensorπ_rightCochain,
    ←Cochain.comp_assoc _ _ _ (show m+n=k by omega) (add_zero n) (by omega)]
  rfl

end
end MaoLuTensorShift

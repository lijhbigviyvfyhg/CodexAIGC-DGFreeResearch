import MaoLuConstantModules.ForgetComparison

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {M N : LeftModule (constantAlgebra (R := k) E)}

theorem constantModuleMap_of_elements (f : M.X⟶N.X)
    (hf : ∀ (q : ℤ) (s : E) (v : M.X.X q),
      f.f q (scalarLinear M q s v)=scalarLinear N q s (f.f q v)) :
    IsMod_Hom (constantAlgebra (R := k) E).X f := by
  apply (isModHom_iff_actionComponent f).2
  intro i j q hij
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a v
  by_cases hi : i=0
  · subst i
    have hq : q=j := by omega
    cases hq
    exact hf j a.val v
  · have ha : a=0 := zeroPiece_eq_zero E i hi a
    subst a
    simp

end
end MaoLuKoszulBimodules

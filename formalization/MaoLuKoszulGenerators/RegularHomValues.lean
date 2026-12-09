import MaoLuKoszulFunctors.RegularHomValues

namespace MaoLuKoszulGenerators
open CategoryTheory DGAlgebra HomologicalComplex MaoLuKoszulFunctors MaoLuDual MaoLuBimod
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem regularHom_homogeneous_value (N : LeftModule A) (r : ℤ)
    (f : aLinearCochains (regularModule A) N r) (p q : ℤ) (h : p+r=q) (a : A.X.X p) :
    f.val.v p q h a = (r*p).negOnePow •
      homogeneousAction N p r q h a (regularHomEvaluate N r f) := by
  have hf := Cochain.congr_v (f.property p (p+r) rfl a) 0 q (by omega)
  rw [Cochain.comp_v _ _ rfl 0 p q (by omega) h,Cochain.units_smul_v,
    Cochain.comp_v _ _ (by omega) 0 r q (by omega) (by omega)] at hf
  have hf' := congrArg (fun t => t (unitElem A)) hf
  change f.val.v p q h (mulElem A p 0 p (add_zero p) a (unitElem A)) =
    (r*p).negOnePow • homogeneousAction N p r q h a (regularHomEvaluate N r f) at hf'
  rw [mulElem_unit_right] at hf'
  exact hf'

end
end MaoLuKoszulGenerators

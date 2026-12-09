import MaoLuConstantModules.ForgetComparison
import DGAlgebra.ModuleHomotopy

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open CochainComplex.HomComplex
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {M N : LeftModule (constantAlgebra (R := k) E)}

theorem constantActionCochain_zero (M : LeftModule (constantAlgebra (R := k) E)) (i : ℤ) :
    actionCochain M i 0=0 := by
  apply Cochain.ext
  intro p q hpq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change homogeneousAction M i p q (by omega) 0 m=0
  rw [map_zero,LinearMap.zero_apply]

def ordinaryLinearToBase (p q : ℤ) (f : (ordinaryComplex M).X p⟶(ordinaryComplex N).X q) :
    M.X.X p→ₗ[k]N.X.X q where
  toFun := f
  map_add' := f.hom.map_add
  map_smul' r m := by
    have hf := f.hom.map_smul (algebraMap k E r) m
    change f (scalarLinear M p (algebraMap k E r) m)=
      scalarLinear N q (algebraMap k E r) (f m) at hf
    simpa only [scalarLinear_algebraMap] using hf

def ordinaryCochainToBase {n : ℤ} (f : Cochain (ordinaryComplex M) (ordinaryComplex N) n) :
    Cochain M.X N.X n :=
  Cochain.mk (fun p q hpq => ModuleCat.ofHom (ordinaryLinearToBase p q (f.v p q hpq)))

theorem ordinaryCochainToBase_linear {n : ℤ}
    (f : Cochain (ordinaryComplex M) (ordinaryComplex N) n) :
    IsALinear (ordinaryCochainToBase f) := by
  intro i t hi a
  by_cases hi0 : i=0
  · subst i
    simp only [mul_zero,Int.negOnePow_zero,one_smul]
    apply Cochain.ext
    intro p q hpq
    rw [Cochain.comp_v _ _ hi p p q (by omega) (by omega),
      Cochain.comp_v _ _ (by omega) p q q (by omega) (by omega)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change (f.v p q (by omega)) (scalarLinear M p a.val m)=
      scalarLinear N q a.val ((f.v p q (by omega)) m)
    exact (f.v p q (by omega)).hom.map_smul a.val m
  · have ha : a=0 := zeroPiece_eq_zero E i hi0 a
    subst a
    rw [constantActionCochain_zero,constantActionCochain_zero]
    simp

def ordinaryModuleCochain {n : ℤ} (f : Cochain (ordinaryComplex M) (ordinaryComplex N) n) :
    aLinearCochains M N n := ⟨ordinaryCochainToBase f,ordinaryCochainToBase_linear f⟩

end
end MaoLuKoszulBimodules

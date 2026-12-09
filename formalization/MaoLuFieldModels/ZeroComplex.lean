import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Category.ModuleCat.Abelian

namespace MaoLuFieldModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {k : Type} [Field k]

def zeroComplex (V : ℤ→ModuleCat.{0} k) : CochainComplex (ModuleCat.{0} k) ℤ where
  X := V
  d _ _ := 0
  shape _ _ _ := rfl

def zeroComplexHomologyIso (V : ℤ→ModuleCat.{0} k) (i : ℤ) :
    (zeroComplex V).homology i≅V i :=
  ((zeroComplex V).isoHomologyπ (i-1) i (by simp) rfl).symm ≪≫
    (zeroComplex V).iCyclesIso i (i+1) (by simp) rfl

theorem zeroComplex_homologyπ_iso (V : ℤ→ModuleCat.{0} k) (i : ℤ) :
    (zeroComplex V).homologyπ i≫(zeroComplexHomologyIso V i).hom=(zeroComplex V).iCycles i := by
  simp only [zeroComplexHomologyIso,Iso.trans_hom,Iso.symm_hom,
    HomologicalComplex.isoHomologyπ_hom_inv_id_assoc,HomologicalComplex.iCyclesIso_hom]

theorem zeroComplex_homotopic_eq {V W : ℤ→ModuleCat.{0} k}
    (f g : zeroComplex V⟶zeroComplex W) (h : Homotopy f g) : f=g := by
  apply HomologicalComplex.hom_ext
  intro i
  simpa only [dNext,prevD,AddMonoidHom.mk'_apply,zeroComplex,zero_comp,comp_zero,zero_add]
    using h.comm i

end
end MaoLuFieldModels

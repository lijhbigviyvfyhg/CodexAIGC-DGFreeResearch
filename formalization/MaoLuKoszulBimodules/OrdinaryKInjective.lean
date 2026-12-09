import MaoLuKoszulBimodules.OrdinaryCochainDifferential
import DGAlgebra.ModuleResolvingSubcategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

namespace MaoLuKoszulBimodules
open Module CategoryTheory CategoryTheory.Limits HomologicalComplex DGAlgebra
open MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]

theorem moduleAcyclic_underlying {A : DGAlgebra.Algebra k} (M : LeftModule A)
    (hM : moduleAcyclic A ((toModuleHomotopy A).obj M)) : M.X.Acyclic := by
  intro q
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
  exact ((homotopyModuleCohomologyFactors A q).app M).isZero_iff.1 (hM q)

theorem ordinaryComplex_acyclic_of_underlying (M : LeftModule (constantAlgebra (R := k) E))
    (hM : M.X.Acyclic) : (ordinaryComplex M).Acyclic := by
  intro q
  rw [(ordinaryComplex M).exactAt_iff' (q-1) q (q+1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro v hv
  have hb : (M.X.sc' (q-1) q (q+1)).Exact :=
    (M.X.exactAt_iff' (q-1) q (q+1) (by simp) (by simp)).1 (hM q)
  obtain ⟨w,hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 hb v hv
  exact ⟨w,hw⟩

theorem isKInjective_of_ordinary_nullHomotopy (I : LeftModule (constantAlgebra (R := k) E))
    (hI : ∀ (M : CochainComplex (ModuleCat.{0} E) ℤ), M.Acyclic→
      ∀ f : M⟶ordinaryComplex I, Nonempty (Homotopy f 0)) : IsKInjective I := by
  apply (isKInjective_iff I).2
  rintro ⟨M⟩ hM
  constructor
  intro f g
  obtain ⟨f,rfl⟩ := (toModuleHomotopy (constantAlgebra (R := k) E)).map_surjective f
  obtain ⟨g,rfl⟩ := (toModuleHomotopy (constantAlgebra (R := k) E)).map_surjective g
  apply (toModuleHomotopy_map_eq_iff (constantAlgebra (R := k) E) f g).2
  obtain ⟨h⟩ := hI (ordinaryComplex M)
    (ordinaryComplex_acyclic_of_underlying M (moduleAcyclic_underlying M hM))
    (ordinaryMap f-ordinaryMap g)
  exact ordinaryHomotopy_moduleHomotopic (Homotopy.equivSubZero.symm h)

theorem isKInjective_of_iso {A : DGAlgebra.Algebra k} {I J : LeftModule A}
    (e : I≅J) (hI : IsKInjective I) : IsKInjective J :=
  (isKInjective_iff J).2 ((homotopyKInjective A).prop_of_iso
    ((toModuleHomotopy A).mapIso e) ((isKInjective_iff I).1 hI))

end
end MaoLuKoszulBimodules

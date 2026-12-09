import MaoLuDerivedTensor.FieldContraction
import DGAlgebra.ModuleFreeProjective

namespace MaoLuDerivedTensor
open CategoryTheory HomologicalComplex DGAlgebra Limits
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem field_acyclic_zero_in_homotopy (N : Complex.{u,u} k) (hN : N.Acyclic) :
    IsZero ((HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)).obj N) := by
  apply (IsZero.iff_id_eq_zero _).2
  have he := HomotopyCategory.eq_of_homotopy (𝟙 N) 0 (fieldContraction N hN)
  simpa only [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero] using he

theorem field_freeModule_projective (A : DGAlgebra.Algebra k) (V : Complex.{u,u} k) :
    IsKProjective (freeModule A V) := by
  apply (isKProjective_iff _).2
  rintro ⟨N⟩ hN
  have hNX : N.X.Acyclic := fun i => (exactAt_iff_isZero_homology N.X i).2 (hN i)
  have hz := field_acyclic_zero_in_homotopy N.X hNX
  letI : Subsingleton ((HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)).obj V ⟶
      (HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)).obj N.X) :=
    subsingleton_of_forall_eq 0 (fun f => hz.eq_of_tgt f 0)
  let e : ((toModuleHomotopy A).obj (freeModule A V) ⟶ (toModuleHomotopy A).obj N) ≃
      ((HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)).obj V ⟶
        (HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)).obj N.X) :=
    (freeModuleHomotopyAdjunction A).homEquiv _ _
  exact e.subsingleton

theorem isKProjective_of_moduleIso {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}
    {P Q : LeftModule A} (e : P ≅ Q) (hP : IsKProjective P) : IsKProjective Q :=
  (isKProjective_iff Q).2 ((homotopyKProjective A).prop_of_iso
    ((toModuleHomotopy A).mapIso e) ((isKProjective_iff P).1 hP))

end
end MaoLuDerivedTensor

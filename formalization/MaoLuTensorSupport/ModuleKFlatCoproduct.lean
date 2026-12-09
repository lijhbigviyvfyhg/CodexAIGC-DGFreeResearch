import MaoLuTensorSupport.ModuleKFlat
import MaoLuTensorSupport.RelativeTensorCoproduct
import DGAlgebra.ModuleCohomologyCoproduct
import DGAlgebra.ModuleFreeGraded

universe u
open CategoryTheory HomologicalComplex Limits
open scoped ZeroObject
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem complexAcyclic_coproduct {S : Type u} (K : S → Complex.{u, u} R)
    (hK : ∀ s, (K s).Acyclic) : (∐ K).Acyclic := by
  intro n
  have hH (s : S) : IsZero ((K s).homology n) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hK s n)
  have hsum : IsZero (∐ fun s => (K s).homology n) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply Cofan.IsColimit.hom_ext (coproductIsCoproduct (fun s => (K s).homology n))
    intro s
    exact (hH s).eq_of_src _ _
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
  exact hsum.of_iso (complexCoproductCohomologyIso K n)

theorem isKFlat_coproduct {S : Type u} (P : S → LeftModule A) (hP : ∀ s, IsKFlat (P s)) :
    IsKFlat (∐ P) := by
  intro M hM
  exact complexAcyclic_of_iso (relativeTensorCoproductIso M P)
    (complexAcyclic_coproduct (fun s => relativeTensor M (P s)) (fun s => hP s M hM))

theorem isKFlat_moduleCoproduct {S : Type u} (P : S → LeftModule A) (hP : ∀ s, IsKFlat (P s)) :
    IsKFlat (moduleCoproduct P) := by
  let e : moduleCoproduct P ≅ ∐ P :=
    (moduleCoproductIsColimit P).coconePointUniqueUpToIso (coproductIsCoproduct P)
  apply (isKFlat_iff _).2
  exact (homotopyKFlat A).prop_of_iso ((toModuleHomotopy A).mapIso e.symm)
    ((isKFlat_iff _).1 (isKFlat_coproduct P hP))

end DGAlgebra

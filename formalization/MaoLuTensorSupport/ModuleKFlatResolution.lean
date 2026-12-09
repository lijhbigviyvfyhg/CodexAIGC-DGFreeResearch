import MaoLuTensorSupport.ModuleKFlatCoproduct
import MaoLuTensorSupport.ModuleProjectiveGeneration

universe u
open CategoryTheory HomologicalComplex Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem isKProjective_isKFlat (P : LeftModule A) (hP : IsKProjective P) : IsKFlat P := by
  apply (isKFlat_iff P).2
  apply ModuleProjectiveGeneration.projective (homotopyKFlat A) ?_ ?_ P hP
  · intro S M hM
    exact (isKFlat_iff _).1 (isKFlat_moduleCoproduct M (fun s => (isKFlat_iff _).2 (hM s)))
  · exact (isKFlat_iff _).1 (isKFlat_regularModule A)

theorem IsFreeModule.isKFlat {P : LeftModule A} (hP : IsFreeModule A P) : IsKFlat P :=
  isKProjective_isKFlat P (hP.isKProjective A)

structure KFlatResolution (M : LeftModule A) where
  source : LeftModule A
  map : source ⟶ M
  flat : IsKFlat source
  quasiIso : IsQuasiIso map

def KProjectiveResolution.toKFlatResolution {M : LeftModule A} (ρ : KProjectiveResolution M) :
    KFlatResolution M where
  source := ρ.source
  map := ρ.map
  flat := isKProjective_isKFlat ρ.source ρ.projective
  quasiIso := ρ.quasiIso

def moduleKFlatResolution (M : LeftModule A) : KFlatResolution M :=
  (moduleKProjectiveResolution M).toKFlatResolution

def HasEnoughKFlats (A : Algebra R) : Prop :=
  ∀ M : LeftModule A, Nonempty (KFlatResolution M)

theorem hasEnoughKFlats (A : Algebra R) : HasEnoughKFlats A :=
  fun M => ⟨moduleKFlatResolution M⟩

end DGAlgebra

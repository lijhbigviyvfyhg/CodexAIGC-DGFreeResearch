import MaoLuTiltingAction

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits DGAlgebra
noncomputable section
variable {R : Type} [CommRing R] (A : DGAlgebra.Algebra R)

def moduleSequenceCofanIsColimit (P : ℕ→LeftModule A) :
    IsColimit (Cofan.mk (moduleSequenceSum P) (moduleSequenceι P)) := by
  refine mkCofanColimit _ (fun s => moduleSequenceDesc P s.inj) ?_ ?_
  · intro s n
    exact moduleSequenceι_desc P s.inj n
  · intro s m hm
    apply Cofan.IsColimit.hom_ext (moduleCoproductIsColimit (fun n : ULift.{0} ℕ => P n.down))
    intro n
    exact (hm n.down).trans (moduleSequenceι_desc P s.inj n.down).symm

def derivedSequenceCofan (P : ℕ→LeftModule A) : Cofan (fun n => (toDerived A).obj (P n)) :=
  Cofan.mk ((toDerived A).obj (moduleSequenceSum P)) (fun n => (toDerived A).map (moduleSequenceι P n))

def derivedSequenceCofanIsColimit (P : ℕ→LeftModule A) : IsColimit (derivedSequenceCofan A P) :=
  isColimitCofanMkObjOfIsColimit (toDerived A) P (moduleSequenceι P) (moduleSequenceCofanIsColimit A P)

theorem resolutionDifference_inj (N : LeftModule A) (n : ℕ) :
    moduleSequenceι (moduleResolutionSequence N) n≫moduleResolutionSequenceDifferential N=
      moduleSequenceι (moduleResolutionSequence N) n-
        moduleResolutionTransition N n≫moduleSequenceι (moduleResolutionSequence N) (n+1) := by
  change moduleSequenceι _ n≫(𝟙 _-moduleSequenceShift _ (moduleResolutionTransition N))=_
  rw [Preadditive.comp_sub,Category.comp_id,moduleSequenceShift_ι]

end
end MaoLuExactModels

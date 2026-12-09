import MaoLuFiniteCohomology.FiniteProperty

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits DGAlgebra HomologicalComplex
open MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulGenerators MaoLuKoszulRestricted
noncomputable section
variable {k : Type} [Field k]

def originalResidueComplexIso (D : DGData k) :
    (trivialModule D).X ≅ constantComplex (R := k) k :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    change 𝟙 _ ≫ (constantComplex (R := k) k).d i j = (trivialComplex k).d i j ≫ 𝟙 _
    rw [trivialComplex_d, constantComplex_d, zero_comp, comp_zero])

def originalResidueCohomologyIso (D : DGData k) (q : ℤ) :
    (derivedCohomology (dgAlgebra D) q).obj ((toDerived (dgAlgebra D)).obj (trivialModule D)) ≅
      (constantComplex (R := k) k).X q :=
  (derivedCohomologyFactors (dgAlgebra D) q).app (trivialModule D) ≪≫
    (homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) q).mapIso (originalResidueComplexIso D) ≪≫
      constantHomologyIso k q

theorem originalResidue_finiteCohomology (D : DGData k) :
    finiteCohomology (dgAlgebra D) ((toDerived (dgAlgebra D)).obj (trivialModule D)) := by
  refine ⟨fun q => ?_, Set.finite_singleton (0 : ℤ) |>.subset ?_⟩
  · letI : Module.Finite k ((constantComplex (R := k) k).X q) :=
      Module.Finite.of_injective (zeroPiece (R := k) k q).subtype Subtype.val_injective
    exact Module.Finite.equiv (originalResidueCohomologyIso D q).symm.toLinearEquiv
  · intro q hq
    by_contra h
    have hq0 : q ≠ 0 := by simpa using h
    haveI : Subsingleton ((constantComplex (R := k) k).X q) := ⟨fun x y =>
      (zeroPiece_eq_zero k q hq0 x).trans (zeroPiece_eq_zero k q hq0 y).symm⟩
    exact hq (ModuleCat.isZero_iff_subsingleton.2 inferInstance |>.of_iso (originalResidueCohomologyIso D q))

theorem originalResidueCells1_finiteCohomology (k : Type) [Field k] :
    originalResidueCells1 k ≤ finiteCohomology (dgAlgebra (data1 k)) :=
  retractCells_minimal _ _ inferInstance inferInstance
    (fun _ _ j r h hY => finiteCohomology_retract _ j r h hY) (originalResidue_finiteCohomology (data1 k))

theorem originalResidueCells2_finiteCohomology (k : Type) [Field k] :
    originalResidueCells2 k ≤ finiteCohomology (dgAlgebra (data2 k)) :=
  retractCells_minimal _ _ inferInstance inferInstance
    (fun _ _ j r h hY => finiteCohomology_retract _ j r h hY) (originalResidue_finiteCohomology (data2 k))

end
end MaoLuFiniteCohomology


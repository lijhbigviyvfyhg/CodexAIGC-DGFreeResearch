import MaoLuDoubleCentralizer.LeftOperators

namespace MaoLuDoubleCentralizer
open Module CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuConstantModules MaoLuKoszulBimodules MaoLuBimod
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

theorem resolutionLeftOperator_mul (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i j q : ℤ) (h : i+j=q) (a : zAlgPiece k i) (b : zAlgPiece k j) :
    moduleCochainComp (resolutionLeftOperator S φ j b) (resolutionLeftOperator S φ i a) (by omega)=
      resolutionLeftOperator S φ q (mulElem (dgAlgebra D) i j q h a b) := by
  apply Subtype.ext
  change (actionCochain (vectorModule S) j b).comp
    (actionCochain (vectorModule S) i a) (by omega)=
    actionCochain (vectorModule S) q (mulElem (dgAlgebra D) i j q h a b)
  apply Cochain.ext
  intro p s hs
  rw [Cochain.comp_v _ _ (show j+i=q by omega) p (p+j) s rfl (by omega)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  let M := InternalModule.toBimodObj (dgAlgebra D) (vectorModule S)
  change leftElem M i (p+j) s (by omega) a (leftElem M j p (p+j) (by omega) b m)=
    leftElem M q p s (by omega) (mulElem (dgAlgebra D) i j q h a b) m
  exact (leftElem_assoc' M i j p q (p+j) s h (by omega) (by omega) a b m).symm

theorem resolutionLeftOperator_unit (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    resolutionLeftOperator S φ 0 (algebraUnitComponent (dgAlgebra D) 1)=
      endIdentity (resolutionExtModule S φ) := by
  apply Subtype.ext
  apply Cochain.ext₀
  intro p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  have hu := congrArg (fun f : (vectorComplex S).X p⟶(vectorComplex S).X p => f m)
    (actionComponent_unit (dgAlgebra D) (vectorModule S) p)
  simpa only [resolutionLeftOperator,actionCochain,Cochain.mk_v,homogeneousAction,
    TensorProduct.curry_apply,ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,ModuleCat.MonoidalCategory.whiskerRight_apply,
    endIdentity,Cochain.ofHom_v,HomologicalComplex.id_f,ModuleCat.id_apply] using hu

end
end MaoLuDoubleCentralizer

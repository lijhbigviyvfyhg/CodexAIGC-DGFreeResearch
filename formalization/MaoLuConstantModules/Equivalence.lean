import MaoLuConstantModules.ReverseMaps
import MaoLuConstantModules.FromOrdinary

namespace MaoLuConstantModules
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem scalarLinear_fromOrdinary (K : CochainComplex (ModuleCat S) ℤ)
    (q : ℤ) (s : S) (m : (K.X q)) :
    scalarLinear (fromOrdinaryObject (R := R) K) q s m=s • m := by
  change actionComponent (ordinaryGradedAction (R := R) K).toModule 0 q q (zero_add q)
    (scalarElement s ⊗ₜ[R] m)=_
  rw [GradedAction.actionComponent_toModule]
  change ordinaryActionComponent (R := R) K 0 q q (zero_add q) (scalarElement s ⊗ₜ[R] m)=_
  rw [ordinaryActionComponent_zero]
  rfl

def ordinaryObjectComponentMap (K : CochainComplex (ModuleCat S) ℤ) (q : ℤ) :
    (ordinaryComplex (fromOrdinaryObject (R := R) K)).X q ⟶ K.X q :=
  ModuleCat.ofHom
    (X := (ordinaryComplex (fromOrdinaryObject (R := R) K)).X q) (Y := K.X q) {
      toFun := fun x => x
      map_add' _ _ := rfl
      map_smul' s m := scalarLinear_fromOrdinary K q s m }

def ordinaryObjectComponentIso (K : CochainComplex (ModuleCat S) ℤ) (q : ℤ) :
    (ordinaryComplex (fromOrdinaryObject (R := R) K)).X q ≅ K.X q := by
  letI : IsIso (ordinaryObjectComponentMap (R := R) K q) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact Function.bijective_id
  exact asIso (ordinaryObjectComponentMap (R := R) K q)

def ordinaryObjectIso (K : CochainComplex (ModuleCat S) ℤ) :
    ordinaryComplex (fromOrdinaryObject (R := R) K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (ordinaryObjectComponentIso K)
    (by
      intro p q _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      rfl)

instance toOrdinary_essSurj : (toOrdinary (R := R) (S := S)).EssSurj where
  mem_essImage K := ⟨fromOrdinaryObject (R := R) K,⟨ordinaryObjectIso K⟩⟩

instance toOrdinary_isEquivalence : (toOrdinary (R := R) (S := S)).IsEquivalence where

def constantModuleEquivalence :
    LeftModule (constantAlgebra (R := R) S) ≌ CochainComplex (ModuleCat S) ℤ :=
  (toOrdinary (R := R) (S := S)).asEquivalence

end
end MaoLuConstantModules

import MaoLuFiniteCells.FiniteFreeDerivedHom
import MaoLuFiniteCells.OrdinaryHomotopyExact
import MaoLuLocalTilting.CoordinateStalk

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex Module
open scoped ZeroObject
noncomputable section
variable {S : Type} [CommRing S] [Nontrivial S]
local instance finiteFreeDerivedModelsCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

def HasFiniteFreeModel : ObjectProperty (DerivedCategory (ModuleCat.{0} S)) := fun X =>
  ∃ K : CochainComplex (ModuleCat.{0} S) ℤ, FiniteFreeComplex K ∧
    Nonempty ((DerivedCategory.Q (C := ModuleCat S)).obj K≅X)

instance hasFiniteFreeModel_iso : (HasFiniteFreeModel (S := S)).IsClosedUnderIsomorphisms where
  of_iso e hX := by
    obtain ⟨K,hK,⟨a⟩⟩ := hX
    exact ⟨K,hK,⟨a≪≫e⟩⟩

theorem finiteFreeComplex_zero : FiniteFreeComplex (0 : CochainComplex (ModuleCat.{0} S) ℤ) := by
  letI (i : ℤ) : Subsingleton ((0 : CochainComplex (ModuleCat.{0} S) ℤ).X i) :=
    ModuleCat.isZero_iff_subsingleton.mp
      ((HomologicalComplex.eval (ModuleCat S) (ComplexShape.up ℤ) i).map_isZero (isZero_zero _))
  exact ⟨fun _ => 0,⟨fun i => Basis.empty _⟩,by simp [Function.support]⟩

instance hasFiniteFreeModel_zero : (HasFiniteFreeModel (S := S)).ContainsZero where
  exists_zero := ⟨0,isZero_zero _,0,finiteFreeComplex_zero,
    ⟨((DerivedCategory.Q (C := ModuleCat S)).map_isZero (isZero_zero _)).iso (isZero_zero _)⟩⟩

theorem hasFiniteFreeModel_shift {X : DerivedCategory (ModuleCat.{0} S)}
    (hX : HasFiniteFreeModel X) (n : ℤ) : HasFiniteFreeModel (X⟦n⟧) := by
  obtain ⟨K,hK,⟨e⟩⟩ := hX
  exact ⟨K⟦n⟧,finiteFreeComplex_shift hK n,
    ⟨((DerivedCategory.Q (C := ModuleCat S)).commShiftIso n).app K≪≫(shiftFunctor _ n).mapIso e⟩⟩

instance hasFiniteFreeModel_shiftStable : (HasFiniteFreeModel (S := S)).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ hX => hasFiniteFreeModel_shift hX n⟩

theorem hasFiniteFreeModel_single (p : ℤ) : HasFiniteFreeModel
    ((DerivedCategory.Q (C := ModuleCat S)).obj
      ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S))) := by
  let K := MaoLuLocalTilting.coordinateStalk S p
  have hK : FiniteFreeComplex K :=
    ⟨MaoLuLocalTilting.coordinateStalkRank p,⟨MaoLuLocalTilting.coordinateStalkBasis S p⟩,
      MaoLuLocalTilting.coordinateStalk_finite p⟩
  let e : K≅(single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S) :=
    MaoLuLocalTilting.supportedAtSingleIso K p (MaoLuLocalTilting.coordinateStalk_supported S p)≪≫
      (single (ModuleCat S) (ComplexShape.up ℤ) p).mapIso (MaoLuLocalTilting.coordinateStalkComponentIso S p)
  exact ⟨K,hK,⟨(DerivedCategory.Q (C := ModuleCat S)).mapIso e⟩⟩

end
end MaoLuFiniteCells

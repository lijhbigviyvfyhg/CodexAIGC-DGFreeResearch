import MaoLuKoszulPerfect.PaperCompactUnits
import MaoLuKoszulPerfect.AdjunctionFullyFaithful

namespace MaoLuKoszulPerfect
open CategoryTheory DGAlgebra MaoLuBimod MaoLuKoszulFunctors MaoLuKoszulAdjunction
open MaoLuDG MaoLuExt
noncomputable section

/-- The full subcategory consists of the actual compact objects in D(A). -/
def perfectObjects {R : Type} [CommRing R] (A : DGAlgebra.Algebra R) : ObjectProperty (Derived A) :=
  MaoLuCompact.IsCompact.{1,1,0}

def koszulPerfectFunctor1 (k : Type) [Field k] :=
  (perfectObjects (dgAlgebra (data1 k))).ι ⋙ (koszulHomFunctor1 k).rightOp

def koszulPerfectFunctor2 (k : Type) [Field k] :=
  (perfectObjects (dgAlgebra (data2 k))).ι ⋙ (koszulHomFunctor2 k).rightOp

/-- Actual inverse maps on Hom sets, using the proved canonical derived unit. -/
def koszulPerfectFullyFaithful1 (k : Type) [Field k] : (koszulPerfectFunctor1 k).FullyFaithful :=
  adjunctionRestrictionFullyFaithful (koszulDerivedHomAdjunction1 k) _
    (koszulDerivedUnitCompact1_isIso k)

def koszulPerfectFullyFaithful2 (k : Type) [Field k] : (koszulPerfectFunctor2 k).FullyFaithful :=
  adjunctionRestrictionFullyFaithful (koszulDerivedHomAdjunction2 k) _
    (koszulDerivedUnitCompact2_isIso k)

instance koszulPerfectFunctor1_full (k : Type) [Field k] : (koszulPerfectFunctor1 k).Full :=
  (koszulPerfectFullyFaithful1 k).full
instance koszulPerfectFunctor1_faithful (k : Type) [Field k] : (koszulPerfectFunctor1 k).Faithful :=
  (koszulPerfectFullyFaithful1 k).faithful
instance koszulPerfectFunctor2_full (k : Type) [Field k] : (koszulPerfectFunctor2 k).Full :=
  (koszulPerfectFullyFaithful2 k).full
instance koszulPerfectFunctor2_faithful (k : Type) [Field k] : (koszulPerfectFunctor2 k).Faithful :=
  (koszulPerfectFullyFaithful2 k).faithful

theorem koszulHomCompact_bijective1 (k : Type) [Field k]
    (X Y : Derived (dgAlgebra (data1 k))) (hY : MaoLuCompact.IsCompact.{1,1,0} Y) :
    Function.Bijective ((koszulHomFunctor1 k).rightOp.map :
      (X ⟶ Y) → ((koszulHomFunctor1 k).rightOp.obj X ⟶ (koszulHomFunctor1 k).rightOp.obj Y)) :=
  adjunction_map_bijective (koszulDerivedHomAdjunction1 k) X Y (koszulDerivedUnitCompact1_isIso k Y hY)

theorem koszulHomCompact_bijective2 (k : Type) [Field k]
    (X Y : Derived (dgAlgebra (data2 k))) (hY : MaoLuCompact.IsCompact.{1,1,0} Y) :
    Function.Bijective ((koszulHomFunctor2 k).rightOp.map :
      (X ⟶ Y) → ((koszulHomFunctor2 k).rightOp.obj X ⟶ (koszulHomFunctor2 k).rightOp.obj Y)) :=
  adjunction_map_bijective (koszulDerivedHomAdjunction2 k) X Y (koszulDerivedUnitCompact2_isIso k Y hY)

theorem koszulDerivedCounitCompactImage1_isIso (k : Type) [Field k]
    (X : Derived (dgAlgebra (data1 k))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    IsIso ((koszulDerivedHomAdjunction1 k).counit.app ((koszulHomFunctor1 k).rightOp.obj X)) :=
  adjunction_counit_obj_isIso (koszulDerivedHomAdjunction1 k) X (koszulDerivedUnitCompact1_isIso k X hX)

theorem koszulDerivedCounitCompactImage2_isIso (k : Type) [Field k]
    (X : Derived (dgAlgebra (data2 k))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    IsIso ((koszulDerivedHomAdjunction2 k).counit.app ((koszulHomFunctor2 k).rightOp.obj X)) :=
  adjunction_counit_obj_isIso (koszulDerivedHomAdjunction2 k) X (koszulDerivedUnitCompact2_isIso k X hX)

end
end MaoLuKoszulPerfect

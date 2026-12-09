import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.Algebra.Ring.NegOnePow

namespace MaoLuKoszulExact
open CategoryTheory
noncomputable section
variable {C D : Type*} [Category C] [Category D] [HasShift D ℤ]

def cancelShiftPair (F H : C ⥤ D) (n : ℤ) (e : F ≅ H ⋙ shiftFunctor D (-n)) :
    F ⋙ shiftFunctor D n ≅ H :=
  Functor.isoWhiskerRight e (shiftFunctor D n) ≪≫
    Functor.associator H (shiftFunctor D (-n)) (shiftFunctor D n) ≪≫
    Functor.isoWhiskerLeft H (shiftFunctorCompIsoId D (-n) n (neg_add_cancel n)) ≪≫
    Functor.rightUnitor H

theorem cancelShiftPair_hom_app (F H : C ⥤ D) (n : ℤ)
    (e : F ≅ H ⋙ shiftFunctor D (-n)) (X : C) :
    (cancelShiftPair F H n e).hom.app X =
      (shiftFunctor D n).map (e.hom.app X) ≫
        (shiftFunctorCompIsoId D (-n) n (neg_add_cancel n)).hom.app (H.obj X) := by
  simp [cancelShiftPair]

end
end MaoLuKoszulExact

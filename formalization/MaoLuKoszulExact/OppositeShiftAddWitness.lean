import MaoLuKoszulExact.ReuseOppositeForward

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
namespace MaoLuKoszulExact
variable {C : Type*} [Category C] [HasShift C ℤ]

theorem shiftFunctorAdd_op_hom_app_of_eq (a b : ℤ) (X : Cᵒᵖ)
    (h : -a + -b = -(a+b)) :
    (shiftFunctorAdd Cᵒᵖ a b).hom.app X =
      ((shiftFunctorAdd' C (-a) (-b) (-(a+b)) h).inv.app X.unop).op := by
  simpa only using (shiftFunctorAdd_op_hom_app_direct (C := C) a b X)

end MaoLuKoszulExact

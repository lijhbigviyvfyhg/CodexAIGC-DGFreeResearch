import MaoLuCentralBimod.ElementTensor
import MaoLuCentralBimod.ShiftTensorUnderlying

namespace MaoLuCentralBimod
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuConstantModules MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable (M : Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S))

theorem left_element_component (q : ℤ) (s : S) (m : M.X.X q) :
    ((leftElementAction _ _ (constantElement (R := R) s)).app M).f q m =
      M.actLeft.f q (tmul (constantAlgebra (R := R) S).X M.X 0 q q (zero_add q) (scalarElement s) m) :=
  leftElementAction_component ((forgetRightAction _ _).obj M) q s m

theorem right_element_component (q : ℤ) (s : S) (m : M.X.X q) :
    ((rightElementAction _ _ (constantElement (R := R) s)).app M).f q m =
      M.actRight.f q (tmul M.X (constantAlgebra (R := R) S).X q 0 q (add_zero q) m (scalarElement s)) := by
  change (((ρ_ M.X).inv.f q ≫ (M.X ◁ constantElement s).f q ≫ M.actRight.f q) m) = _
  have hi : (ρ_ M.X).inv.f q = (ρ_ (M.X.X q)).inv ≫
      (M.X.X q ◁ (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv) ≫
        ιTensorObj M.X (𝟙_ (Complex R)) q 0 q (add_zero q) :=
    HomologicalComplex.rightUnitor'_inv M.X q
  rw [hi]
  simp only [Category.assoc]
  rw [tensorLeft_component_map_assoc,←whiskerLeft_comp_assoc,constantElement_component]
  change M.actRight.f q (tmul M.X _ q 0 q _ m (constantElement0 (R := R) s 1)) = _
  congr 2
  apply Subtype.ext
  exact one_smul R s

theorem centralScalarEnd_rightElement (N : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (centralScalarEnd N s).hom =
      (rightElementAction _ _ (constantElement (R := R) s)).app (centralBimodule N) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact (scalarEnd_component N s q m).trans
    ((right_element_component (centralBimodule N) q s m).trans
      (central_right_scalar N q s m)).symm

def bimoduleIsoOfScalar {M N : Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)}
    (e : M.X ≅ N.X)
    (hl : ∀ s : S, (leftElementAction _ _ (constantElement (R := R) s)).app M ≫ e.hom =
      e.hom ≫ (leftElementAction _ _ (constantElement (R := R) s)).app N)
    (hr : ∀ s : S, (rightElementAction _ _ (constantElement (R := R) s)).app M ≫ e.hom =
      e.hom ≫ (rightElementAction _ _ (constantElement (R := R) s)).app N) : M ≅ N :=
  Bimod.isoOfIso e (by
    apply tensor_hom_ext
    intro i j q hij a m
    by_cases hi : i = 0
    · subst i
      have hq : q = j := by omega
      cases hq
      have h := congrArg (fun f => f.f j m) (hl a.val)
      change e.hom.f j (((leftElementAction _ _ (constantElement (R := R) a.val)).app M).f j m) =
        ((leftElementAction _ _ (constantElement (R := R) a.val)).app N).f j (e.hom.f j m) at h
      have he := (congrArg (fun x => e.hom.f j x) (left_element_component M j a.val m)).symm.trans
        (h.trans (left_element_component N j a.val (e.hom.f j m)))
      simpa only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerLeft,zero_add] using he
    · have ha : a = 0 := zeroPiece_eq_zero S i hi a
      subst a
      simp) (by
    apply tensor_hom_ext
    intro i j q hij m a
    by_cases hj : j = 0
    · subst j
      have hq : q = i := by omega
      cases hq
      have h := congrArg (fun f => f.f i m) (hr a.val)
      change e.hom.f i (((rightElementAction _ _ (constantElement (R := R) a.val)).app M).f i m) =
        ((rightElementAction _ _ (constantElement (R := R) a.val)).app N).f i (e.hom.f i m) at h
      have he := (congrArg (fun x => e.hom.f i x) (right_element_component M i a.val m)).symm.trans
        (h.trans (right_element_component N i a.val (e.hom.f i m)))
      simpa only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerRight,add_zero] using he
    · have ha : a = 0 := zeroPiece_eq_zero S j hj a
      subst a
      simp)

end
end MaoLuCentralBimod

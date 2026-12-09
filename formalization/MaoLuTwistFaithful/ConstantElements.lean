import MaoLuTwistFaithful.ElementActions

namespace MaoLuTwistFaithful
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt Limits
open MaoLuQuasiIsoPicard
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def constantElement0 (s : S) : ModuleCat.of R R ⟶ (constantComplex (R := R) S).X 0 :=
  ModuleCat.ofHom {
    toFun r := ⟨r • s, by intro h; exact (h rfl).elim⟩
    map_add' _ _ := Subtype.ext (add_smul _ _ _)
    map_smul' _ _ := Subtype.ext (mul_smul _ _ _) }

def constantElement (s : S) : 𝟙_ (Complex R) ⟶ (constantAlgebra (R := R) S).X :=
  mkHomFromSingle (constantElement0 (R := R) s)
    (by intro q _; change constantElement0 s ≫ (0 : _) = 0; simp)

theorem constantElement_component (s : S) :
    (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ≫
      (constantElement (R := R) s).f 0 = constantElement0 s := by
  rw [constantElement, mkHomFromSingle_f, Iso.inv_hom_id_assoc]

theorem graph_left_action_zero (f : S ≃ₐ[R] S) (s : S) (x : zeroPiece (R := R) S 0) :
    (((leftElementAction _ _ (constantElement (R := R) s)).app
      (graph (constantAlgebraIso f).hom)).f 0 x).val = s*x.val := by
  let K := constantComplex (R := R) S
  change (((λ_ K).inv.f 0 ≫ (constantElement s ▷ K).f 0 ≫
    (constantProduct S).multiplication.f 0) x).val = _
  have hi : (λ_ K).inv.f 0 = (λ_ (K.X 0)).inv ≫
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ▷ K.X 0) ≫
        ιTensorObj (𝟙_ (Complex R)) K 0 0 0 (zero_add 0) :=
    HomologicalComplex.leftUnitor'_inv K 0
  rw [hi]
  simp only [Category.assoc]
  rw [tensorRight_component_map_assoc, ←comp_whiskerRight_assoc, constantElement_component]
  erw [(constantProduct S).ι_multiplication]
  change (1 : R) • s * x.val = s * x.val
  rw [one_smul]

theorem graph_right_action_zero (f : S ≃ₐ[R] S) (s : S) (x : zeroPiece (R := R) S 0) :
    (((rightElementAction _ _ (constantElement (R := R) s)).app
      (graph (constantAlgebraIso f).hom)).f 0 x).val = x.val*f s := by
  let K := constantComplex (R := R) S
  change (((ρ_ K).inv.f 0 ≫ (K ◁ constantElement s).f 0 ≫
    (K ◁ (constantMap f.toAlgHom)).f 0 ≫ (constantProduct S).multiplication.f 0) x).val = _
  have hi : (ρ_ K).inv.f 0 = (ρ_ (K.X 0)).inv ≫
      (K.X 0 ◁ (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv) ≫
        ιTensorObj K (𝟙_ (Complex R)) 0 0 0 (add_zero 0) :=
    HomologicalComplex.rightUnitor'_inv K 0
  rw [hi]
  simp only [Category.assoc]
  rw [tensorLeft_component_map_assoc, tensorLeft_component_map_assoc,
    ←whiskerLeft_comp_assoc, constantElement_component,
    (constantProduct S).ι_multiplication]
  change x.val*f ((1 : R) • s) = x.val*f s
  rw [one_smul]

end
end MaoLuTwistFaithful

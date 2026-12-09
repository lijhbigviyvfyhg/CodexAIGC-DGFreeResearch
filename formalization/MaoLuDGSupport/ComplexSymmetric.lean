import MaoLuDGSupport.ComplexKoszulBraiding
import MaoLuDGSupport.ComplexTensorTripleExt
import DGAlgebra.TensorLeftCochain

universe u
set_option maxHeartbeats 1500000
open CategoryTheory MonoidalCategory HomologicalComplex BraidedCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

theorem complexKoszulBraiding_hexagon_forward (K L S : Complex.{u, u} R) :
    (α_ K L S).hom ≫ complexKoszulBraidingHom K (L ⊗ S) ≫ (α_ L S K).hom =
      (complexKoszulBraidingHom K L ▷ S) ≫ (α_ L K S).hom ≫
        (L ◁ complexKoszulBraidingHom K S) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply complexTensorTripleLeft_hom_ext K L S q
  intro i j k h
  simp only [HomologicalComplex.comp_f]
  rw [ιTensorObj_associator_hom'_assoc K L S i j k (i + j) (j + k) q rfl rfl h,
    ι_complexKoszulBraidingHom_assoc]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc]
  erw [braiding_naturality_right_assoc (K.X i) (ιTensorObj L S j k (j + k) rfl)]
  rw [ιTensorObj_associator_hom' L S K j k i (j + k) (i + k) q rfl (by omega) (by omega)]
  rw [ιTensorObj_whiskerRight_f_assoc,
    ← comp_whiskerRight_assoc, ι_complexKoszulBraidingHom,
    units_smul_whiskerRight, comp_whiskerRight]
  simp only [Linear.units_smul_comp, Category.assoc]
  rw [ιTensorObj_associator_hom'_assoc L K S j i k (i + j) (i + k) q (by omega) rfl h,
    ιTensorObj_whiskerLeft_f]
  rw [← whiskerLeft_comp_assoc, ι_complexKoszulBraidingHom,
    units_smul_whiskerLeft, whiskerLeft_comp]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, smul_smul, Category.assoc]
  have hs : (i * (j + k)).negOnePow = (i * j).negOnePow * (i * k).negOnePow := by
    rw [mul_add, Int.negOnePow_add]
  rw [hs, hexagon_forward_assoc]

theorem complexKoszulBraiding_hexagon_reverse (K L S : Complex.{u, u} R) :
    (α_ K L S).inv ≫ complexKoszulBraidingHom (K ⊗ L) S ≫ (α_ S K L).inv =
      (K ◁ complexKoszulBraidingHom L S) ≫ (α_ K S L).inv ≫
        (complexKoszulBraidingHom K S ▷ L) := by
  let e₁ := (α_ S K L) ≪≫ complexKoszulBraidingIso S (K ⊗ L) ≪≫ (α_ K L S)
  let e₂ := tensorIso (complexKoszulBraidingIso S K) (Iso.refl L) ≪≫ (α_ K S L) ≪≫
    tensorIso (Iso.refl K) (complexKoszulBraidingIso S L)
  have he : e₁ = e₂ := by
    apply Iso.ext
    simpa only [e₁, e₂, Iso.trans_hom, tensorIso_hom, tensorHom_id, id_tensorHom,
      complexKoszulBraidingIso] using complexKoszulBraiding_hexagon_forward S K L
  simpa only [e₁, e₂, Iso.trans_inv, tensorIso_inv, tensorHom_id, id_tensorHom,
    complexKoszulBraidingIso] using congrArg Iso.inv he

instance complexSymmetricCategory : SymmetricCategory (Complex.{u, u} R) where
  braiding := complexKoszulBraidingIso
  braiding_naturality_right := fun K {L L'} g => by
    simpa only [id_tensorHom, tensorHom_id] using complexKoszulBraiding_naturality (𝟙 K) g
  braiding_naturality_left := fun {K K'} f L => by
    simpa only [id_tensorHom, tensorHom_id] using complexKoszulBraiding_naturality f (𝟙 L)
  hexagon_forward := complexKoszulBraiding_hexagon_forward
  hexagon_reverse := complexKoszulBraiding_hexagon_reverse
  symmetry := complexKoszulBraidingHom_comp

end DGAlgebra

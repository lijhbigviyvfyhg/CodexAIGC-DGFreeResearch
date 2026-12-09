import MaoLuKoszulShift.ShiftIso

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section

def unitsScalarIso {C : Type*} [Category C] [Preadditive C] (P : C) (u : ℤˣ) : P ≅ P where
  hom := u • 𝟙 P
  inv := u⁻¹ • 𝟙 P
  hom_inv_id := by
    simp only [Linear.units_smul_comp,Linear.comp_units_smul,Category.id_comp,
      smul_smul,inv_mul_cancel,mul_inv_cancel,one_smul]
  inv_hom_id := by
    simp only [Linear.units_smul_comp,Linear.comp_units_smul,Category.id_comp,
      smul_smul,inv_mul_cancel,mul_inv_cancel,one_smul]

def unitsScalarNatIso {C D : Type*} [Category C] [Category D] [Preadditive D]
    (F : C ⥤ D) (u : ℤˣ) : F ≅ F :=
  NatIso.ofComponents (fun P => unitsScalarIso (F.obj P) u) (by
    intro P Q f
    change F.map f ≫ (u • 𝟙 (F.obj Q)) = (u • 𝟙 (F.obj P)) ≫ F.map f
    rw [Linear.comp_units_smul,Linear.units_smul_comp,Category.comp_id,Category.id_comp])

universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem unitsScalarIso_component (P : LeftModule A) (s : ℤˣ) (q : ℤ) (x : P.X.X q) :
    (unitsScalarIso P s).hom.hom.f q x = s • x := by
  change (((forgetModule A).map (s • 𝟙 P)).f q) x = s • x
  rw [(forgetModule A).map_units_smul s (𝟙 P),(forgetModule A).map_id,
    HomologicalComplex.units_smul_f_apply]
  rfl

end
end MaoLuKoszulShift

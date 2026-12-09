import DGAlgebra.ModuleShift
import DGAlgebra.ModuleTensorHom
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-! The signed tensor/shift comparison on homogeneous cochains. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R]

@[reassoc]
theorem ι_tensorShift₂Iso_hom_f (K S : Complex.{u, u} R) (n i j p : ℤ)
    (h : i + j = p) :
    ιTensorObj K (S⟦n⟧) i j p h ≫
        (CochainComplex.mapBifunctorShift₂Iso K S (curriedTensor (ModuleCat R)) n).hom.f p =
      (i * n).negOnePow • ιTensorObj K S i (j + n) (p + n) (by omega) := by
  dsimp only [CochainComplex.mapBifunctorShift₂Iso, Iso.trans_hom,
    HomologicalComplex.comp_f, HomologicalComplex₂.total.mapIso]
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  dsimp only [CochainComplex.mapBifunctorHomologicalComplexShift₂Iso_hom_f_f]
  erw [Category.id_comp]
  simpa using HomologicalComplex₂.ι_totalShift₂Iso_hom_f _ n i j p h (j + n) rfl (p + n) rfl

theorem tensorShift₂Iso_cochain_naturality {K L : Complex.{u, u} R} {m : ℤ}
    (f : Cochain K L m) (S : Complex.{u, u} R) (n : ℤ) :
    (tensorRightCochain f (S⟦n⟧)).comp
        (Cochain.ofHom (CochainComplex.mapBifunctorShift₂Iso L S
          (curriedTensor (ModuleCat R)) n).hom) (add_zero m) =
      (m * n).negOnePow • (Cochain.ofHom (CochainComplex.mapBifunctorShift₂Iso K S
        (curriedTensor (ModuleCat R)) n).hom).comp
          ((tensorRightCochain f S).shift n) (zero_add m) := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := S⟦n⟧)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
  intro i j hip
  change i + j = p at hip
  rw [Cochain.comp_zero_cochain_v, Cochain.units_smul_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.ofHom_v,
    Linear.comp_units_smul, ← Category.assoc,
    ι_tensorRightCochain_v _ _ i j p q (i + m) hip hpq rfl,
    Category.assoc, ι_tensorShift₂Iso_hom_f,
    Linear.comp_units_smul, ← Category.assoc, ι_tensorShift₂Iso_hom_f,
    Linear.units_smul_comp, Cochain.shift_v',
    ι_tensorRightCochain_v _ _ i (j + n) (p + n) (q + n) (i + m)
      (by omega) (by omega) rfl, smul_smul]
  have hsign : ((i + m) * n).negOnePow = (m * n).negOnePow * (i * n).negOnePow := by
    rw [add_mul, Int.negOnePow_add, mul_comm]
  rw [hsign]
  rfl

theorem rightUnitor_inv_f (K : Complex.{u, u} R) (p : ℤ) :
    (ρ_ K).inv.f p = (ρ_ (K.X p)).inv ≫
      (K.X p ◁ (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv) ≫
        ιTensorObj K (𝟙_ (Complex.{u, u} R)) p 0 p (add_zero p) :=
  HomologicalComplex.rightUnitor'_inv K p

theorem rightUnitor_inv_cochain_naturality {K L : Complex.{u, u} R} {m : ℤ}
    (f : Cochain K L m) :
    (Cochain.ofHom (ρ_ K).inv).comp
        (tensorRightCochain f (𝟙_ (Complex.{u, u} R))) (zero_add m) =
      f.comp (Cochain.ofHom (ρ_ L).inv) (add_zero m) := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v,
    Cochain.ofHom_v, Cochain.ofHom_v, rightUnitor_inv_f K p, rightUnitor_inv_f L q]
  simp only [Category.assoc]
  rw [ι_tensorRightCochain_v _ _ p 0 p q q (add_zero p) hpq hpq]
  erw [whisker_exchange_assoc]
  rw [rightUnitor_inv_naturality_assoc]

theorem rightUnitor_hom_cochain_naturality {K L : Complex.{u, u} R} {m : ℤ}
    (f : Cochain K L m) :
    (tensorRightCochain f (𝟙_ (Complex.{u, u} R))).comp
        (Cochain.ofHom (ρ_ L).hom) (add_zero m) =
      (Cochain.ofHom (ρ_ K).hom).comp f (zero_add m) := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.ofHom_v]
  have h := Cochain.congr_v (rightUnitor_inv_cochain_naturality f) p q hpq
  simp only [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v] at h
  apply (cancel_epi ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) p).map
    (ρ_ K).inv)).1
  change (ρ_ K).inv.f p ≫ _ = (ρ_ K).inv.f p ≫ _
  have hK : (ρ_ K).inv.f p ≫ (ρ_ K).hom.f p = 𝟙 _ :=
    congrArg (fun g : K ⟶ K => g.f p) (ρ_ K).inv_hom_id
  have hL : (ρ_ L).inv.f q ≫ (ρ_ L).hom.f q = 𝟙 _ :=
    congrArg (fun g : L ⟶ L => g.f q) (ρ_ L).inv_hom_id
  rw [← Category.assoc, h, Category.assoc, hL, ← Category.assoc, hK]
  simp

theorem cochain_shift_comp {K L P : Complex.{u, u} R} {m l k : ℤ}
    (f : Cochain K L m) (g : Cochain L P l) (h : m + l = k) (n : ℤ) :
    (f.comp g h).shift n = (f.shift n).comp (g.shift n) h := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.shift_v',
    Cochain.comp_v f g h (p + n) (p + m + n) (q + n) (by omega) (by omega),
    Cochain.comp_v _ _ h p (p + m) q rfl (by omega),
    Cochain.shift_v', Cochain.shift_v']

theorem cochain_shift_ofHom {K L : Complex.{u, u} R} (f : K ⟶ L) (n : ℤ) :
    (Cochain.ofHom f).shift n =
      Cochain.ofHom ((CategoryTheory.shiftFunctor (Complex.{u, u} R) n).map f) := by
  apply Cochain.ext₀
  intro p
  rw [Cochain.shift_v']
  rfl

variable {A : Algebra R}

@[reassoc]
theorem ι_tensorShiftUnderlyingIso_hom_f (M : LeftModule A) (n i j p : ℤ)
    (h : i + j = p) :
    ιTensorObj M.X ((𝟙_ (Complex.{u, u} R))⟦n⟧) i j p h ≫
        (tensorShiftUnderlyingIso A M n).hom.f p =
      (i * n).negOnePow • (ιTensorObj M.X (𝟙_ (Complex.{u, u} R))
        i (j + n) (p + n) (by omega) ≫ (ρ_ M.X).hom.f (p + n)) := by
  dsimp only [tensorShiftUnderlyingIso, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.comp_f]
  rw [← Category.assoc, ι_tensorShift₂Iso_hom_f, Linear.units_smul_comp]
  rfl

theorem tensorShiftUnderlyingIso_cochain_naturality {M N : LeftModule A} {m : ℤ}
    (f : Cochain M.X N.X m) (n : ℤ) :
    (tensorRightCochain f ((𝟙_ (Complex.{u, u} R))⟦n⟧)).comp
        (Cochain.ofHom (tensorShiftUnderlyingIso A N n).hom) (add_zero m) =
      (m * n).negOnePow • (Cochain.ofHom (tensorShiftUnderlyingIso A M n).hom).comp
        (f.shift n) (zero_add m) := by
  let U := 𝟙_ (Complex.{u, u} R)
  let σM := (CochainComplex.mapBifunctorShift₂Iso M.X U (curriedTensor (ModuleCat R)) n).hom
  let σN := (CochainComplex.mapBifunctorShift₂Iso N.X U (curriedTensor (ModuleCat R)) n).hom
  let ρM := (CategoryTheory.shiftFunctor (Complex.{u, u} R) n).map (ρ_ M.X).hom
  let ρN := (CategoryTheory.shiftFunctor (Complex.{u, u} R) n).map (ρ_ N.X).hom
  have hu := congrArg (fun g : Cochain (M.X ⊗ U) N.X m => g.shift n)
    (rightUnitor_hom_cochain_naturality f)
  dsimp only at hu
  rw [cochain_shift_comp, cochain_shift_comp, cochain_shift_ofHom,
    cochain_shift_ofHom] at hu
  change ((tensorRightCochain f U).shift n).comp (Cochain.ofHom ρN) (add_zero m) =
    (Cochain.ofHom ρM).comp (f.shift n) (zero_add m) at hu
  change (tensorRightCochain f (U⟦n⟧)).comp (Cochain.ofHom (σN ≫ ρN)) (add_zero m) =
    (m * n).negOnePow • (Cochain.ofHom (σM ≫ ρM)).comp (f.shift n) (zero_add m)
  simp only [Cochain.ofHom_comp]
  rw [← Cochain.comp_assoc _ _ _ (add_zero m) rfl (by omega),
    tensorShift₂Iso_cochain_naturality, Cochain.units_smul_comp,
    Cochain.comp_assoc _ _ _ (zero_add m) (add_zero m) (by omega), hu,
    ← Cochain.comp_assoc _ _ _ rfl (zero_add m) (by omega)]

@[reassoc]
theorem cochain_XIsoOfEq_hom_comp_v {K L : Complex.{u, u} R} {m : ℤ}
    (f : Cochain K L m) (p p' q : ℤ) (hp : p = p') (hpq : p' + m = q) :
    (K.XIsoOfEq hp).hom ≫ f.v p' q hpq = f.v p q (by omega) := by
  subst p'
  simp

theorem cochain_shiftZero_hom_naturality {K L : Complex.{u, u} R} {m : ℤ}
    (f : Cochain K L m) :
    (f.shift 0).comp
        (Cochain.ofHom ((shiftFunctorZero (Complex.{u, u} R) ℤ).hom.app L)) (add_zero m) =
      (Cochain.ofHom ((shiftFunctorZero (Complex.{u, u} R) ℤ).hom.app K)).comp f
        (zero_add m) := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.ofHom_v, Cochain.shift_v',
    CochainComplex.shiftFunctorZero_hom_app_f,
    CochainComplex.shiftFunctorZero_hom_app_f,
    Cochain.v_comp_XIsoOfEq_hom, cochain_XIsoOfEq_hom_comp_v]

theorem cochain_shiftAdd_hom_naturality {K L : Complex.{u, u} R} {m : ℤ}
    (f : Cochain K L m) (a b : ℤ) :
    (f.shift (a + b)).comp
        (Cochain.ofHom ((shiftFunctorAdd (Complex.{u, u} R) a b).hom.app L)) (add_zero m) =
      (Cochain.ofHom ((shiftFunctorAdd (Complex.{u, u} R) a b).hom.app K)).comp
        ((f.shift a).shift b) (zero_add m) := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.ofHom_v]
  simp only [Cochain.shift_v']
  rw [CochainComplex.shiftFunctorAdd_hom_app_f,
    CochainComplex.shiftFunctorAdd_hom_app_f,
    Cochain.v_comp_XIsoOfEq_hom, cochain_XIsoOfEq_hom_comp_v]

end DGAlgebra

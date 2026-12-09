import MaoLuBimod.TensorElements

namespace MaoLuBimod
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

@[simp] theorem module_map_units {M N : ModuleCat R} (f : M ⟶ N) (s : ℤˣ) (x : M) :
    f (s • x)=s • f x := by simp [Units.smul_def]

def braidLinear (K L : Complex R) (q : ℤ) : (K ⊗ L).X q →ₗ[R] (L ⊗ K).X q :=
  (mapBifunctorDesc (K₁:=K) (K₂:=L) (F:=curriedTensor (ModuleCat R))
    (c:=ComplexShape.up ℤ) (fun (i j : ℤ) (h : i+j=q) =>
      (i*j).negOnePow • ((β_ (K.X i) (L.X j)).hom ≫ ιTensorObj L K j i q (by omega)))).hom

@[simp] theorem braidLinear_tmul (K L : Complex R) (i j q : ℤ) (h : i+j=q)
    (a : K.X i) (b : L.X j) :
    braidLinear K L q (tmul K L i j q h a b)=(i*j).negOnePow • tmul L K j i q (by omega) b a := by
  have he := congrArg (fun f : K.X i ⊗ L.X j ⟶ (L ⊗ K).X q => f (a ⊗ₜ[R] b))
    (ι_mapBifunctorDesc (K₁:=K) (K₂:=L) (F:=curriedTensor (ModuleCat R))
      (c:=ComplexShape.up ℤ) (fun (i j : ℤ) (h : i+j=q) =>
        (i*j).negOnePow • ((β_ (K.X i) (L.X j)).hom ≫ ιTensorObj L K j i q (by omega))) i j h)
  simpa only [braidLinear,tmul,ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply,Units.smul_def] using he

theorem braidLinear_units (K L : Complex R) (q : ℤ) (s : ℤˣ) (x : (K ⊗ L).X q) :
    braidLinear K L q (s • x)=s • braidLinear K L q x := by simp [Units.smul_def]

theorem sign_d_left (i j : ℤ) :
    (i*j).negOnePow*j.negOnePow=((i+1)*j).negOnePow := by
  rw [← Int.negOnePow_add]
  congr 1
  ring

theorem sign_d_right (i j : ℤ) :
    i.negOnePow*(i*(j+1)).negOnePow=(i*j).negOnePow := by
  rw [← Int.negOnePow_add,Int.negOnePow_eq_iff]
  exact ⟨i,by ring⟩

def braidMap (K L : Complex R) : K ⊗ L ⟶ L ⊗ K where
  f q := ModuleCat.ofHom (braidLinear K L q)
  comm' p q hpq := by
    change p+1=q at hpq
    apply mapBifunctor.hom_ext (K₁:=K) (K₂:=L) (F:=curriedTensor (ModuleCat R)) (c:=ComplexShape.up ℤ)
    intro i j hij
    change i+j=p at hij
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    change (L ⊗ K).d p q (braidLinear K L p (tmul K L i j p hij a b))=
      braidLinear K L q ((K ⊗ L).d p q (tmul K L i j p hij a b))
    rw [braidLinear_tmul,module_map_units,tmul_d L K j i p q (by omega) hpq,
      tmul_d K L i j p q hij hpq,map_add,braidLinear_units,braidLinear_tmul,braidLinear_tmul]
    rw [smul_add,smul_smul,smul_smul,sign_d_left,sign_d_right]
    exact add_comm _ _

@[simp] theorem braidMap_tmul (K L : Complex R) (i j q : ℤ) (h : i+j=q)
    (a : K.X i) (b : L.X j) :
    (braidMap K L).f q (tmul K L i j q h a b)=(i*j).negOnePow • tmul L K j i q (by omega) b a :=
  braidLinear_tmul K L i j q h a b

theorem braidMap_involutive (K L : Complex R) : braidMap K L ≫ braidMap L K=𝟙 _ := by
  apply tensor_hom_ext
  intro i j q h a b
  change (braidMap L K).f q ((braidMap K L).f q (tmul K L i j q h a b))=tmul K L i j q h a b
  rw [braidMap_tmul,module_map_units,braidMap_tmul,smul_smul,mul_comm j i,Int.units_mul_self,one_smul]

def braidIso (K L : Complex R) : K ⊗ L ≅ L ⊗ K where
  hom := braidMap K L
  inv := braidMap L K
  hom_inv_id := braidMap_involutive K L
  inv_hom_id := braidMap_involutive L K

theorem braid_natural_right (K : Complex R) {L N : Complex R} (f : L ⟶ N) :
    K ◁ f ≫ braidMap K N=braidMap K L ≫ f ▷ K := by
  apply tensor_hom_ext
  intro i j q h a b
  change (braidMap K N).f q ((K ◁ f).f q (tmul K L i j q h a b))=
    (f ▷ K).f q ((braidMap K L).f q (tmul K L i j q h a b))
  rw [tmul_whiskerLeft,braidMap_tmul,braidMap_tmul,module_map_units,tmul_whiskerRight]

theorem braid_natural_left {K L : Complex R} (f : K ⟶ L) (N : Complex R) :
    f ▷ N ≫ braidMap L N=braidMap K N ≫ N ◁ f := by
  apply tensor_hom_ext
  intro i j q h a b
  change (braidMap L N).f q ((f ▷ N).f q (tmul K N i j q h a b))=
    (N ◁ f).f q ((braidMap K N).f q (tmul K N i j q h a b))
  rw [tmul_whiskerRight,braidMap_tmul,braidMap_tmul,module_map_units,tmul_whiskerLeft]

theorem braid_hexagon_forward (K L N : Complex R) :
    (α_ K L N).hom ≫ braidMap K (L ⊗ N) ≫ (α_ L N K).hom=
      (braidMap K L ▷ N) ≫ (α_ L K N).hom ≫ (L ◁ braidMap K N) := by
  apply tensor3_hom_ext
  intro i j k q h a b c
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_assoc_hom',tmul_whiskerLeft,
    tmul_whiskerRight,braidMap_tmul,module_map_units,tmul_units_left,tmul_units_right,smul_smul]
  rw [mul_add,Int.negOnePow_add]
  congr 1
  exact tmul_nested_right_congr L N K j k i (k+i) (i+k) q (by omega) rfl (by omega) b c a

theorem braid_hexagon_reverse (K L N : Complex R) :
    (α_ K L N).inv ≫ braidMap (K ⊗ L) N ≫ (α_ N K L).inv=
      (K ◁ braidMap L N) ≫ (α_ K N L).inv ≫ (braidMap K N ▷ L) := by
  apply (cancel_epi (α_ K L N).hom).1
  simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  apply tensor3_hom_ext
  intro i j k q h a b c
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_assoc_hom',tmul_assoc_inv',
    tmul_whiskerLeft,tmul_whiskerRight,braidMap_tmul,module_map_units,tmul_units_left,tmul_units_right,smul_smul]
  rw [add_mul,Int.negOnePow_add]
  simp only [mul_comm]
  congr 1
  exact tmul_nested_left_congr N K L k i j (k+i) (i+k) q (by omega) rfl (by omega) c a b

instance complexBraided : BraidedCategory (Complex R) where
  braiding := braidIso
  braiding_naturality_right := braid_natural_right
  braiding_naturality_left := braid_natural_left
  hexagon_forward := braid_hexagon_forward
  hexagon_reverse := braid_hexagon_reverse

instance complexSymmetric : SymmetricCategory (Complex R) where
  symmetry := braidMap_involutive

@[simp] theorem complex_braiding_hom (K L : Complex R) :
    (β_ K L).hom=braidMap K L := rfl

end
end MaoLuBimod

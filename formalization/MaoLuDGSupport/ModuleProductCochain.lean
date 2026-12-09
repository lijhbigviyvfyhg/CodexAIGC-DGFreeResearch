import MaoLuDGSupport.ComplexFanCochain
import MaoLuDGSupport.ModuleLimits
import DGAlgebra.ModuleCochainComponents

universe u
open CategoryTheory HomologicalComplex MonoidalCategory Limits
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {S : Type u}
  (M : S → LeftModule A) {N : LeftModule A}

abbrev moduleProduct : LeftModule A := ∏ᶜ M

abbrev moduleProductπ (s : S) : moduleProduct M ⟶ M s := Pi.π M s

def moduleProductUnderlyingIsLimit :
    IsLimit (Fan.mk (moduleProduct M).X (fun s => (moduleProductπ M s).hom)) :=
  isLimitOfHasProductOfPreservesLimit (forgetModule A) M

def moduleProductCochainLift {n : ℤ} (f : ∀ s, aLinearCochains N (M s) n) :
    aLinearCochains N (moduleProduct M) n :=
  ⟨complexFanCochainLift (fun s => (M s).X) (fun s => (moduleProductπ M s).hom)
    (moduleProductUnderlyingIsLimit M) (fun s => (f s).val), by
    apply (isALinear_iff_components _).2
    intro i j q h
    apply Fan.IsLimit.hom_ext (complexFanComponentIsLimit (fun s => (M s).X)
      (fun s => (moduleProductπ M s).hom) (moduleProductUnderlyingIsLimit M) q)
    intro s
    simp only [fan_mk_proj]
    rw [Category.assoc, complexFanCochainLift_π_v]
    simp only [Linear.units_smul_comp, Category.assoc]
    rw [(isModHom_iff_actionComponent (moduleProductπ M s).hom).1
      (Mod_.Hom.isMod_Hom _) i (j + n) q (by omega)]
    rw [← whiskerLeft_comp_assoc, complexFanCochainLift_π_v]
    exact (isALinear_iff_components _).1 (f s).property i j q h⟩

theorem moduleProductCochainLift_π {n : ℤ} (f : ∀ s, aLinearCochains N (M s) n) (s : S) :
    (moduleProductCochainLift M f).val.comp (Cochain.ofHom (moduleProductπ M s).hom)
      (add_zero n) = (f s).val :=
  complexFanCochainLift_π _ _ _ _ s

theorem moduleProductCochainLift_δ {n m : ℤ} (f : ∀ s, aLinearCochains N (M s) n) :
    δ n m (moduleProductCochainLift M f).val =
      (moduleProductCochainLift M (fun s => moduleHomDifferential N (M s) n m (f s))).val :=
  complexFanCochainLift_δ _ _ _ _

theorem moduleProduct_homotopic (f g : N ⟶ moduleProduct M)
    (hf : ∀ s, ModuleHomotopic (f ≫ moduleProductπ M s) (g ≫ moduleProductπ M s)) :
    ModuleHomotopic f g := by
  let t (s : S) : aLinearCochains N (M s) (-1) := Classical.choose (hf s)
  have ht (s : S) : δ (-1) 0 (t s).val =
      Cochain.ofHom (f ≫ moduleProductπ M s).hom - Cochain.ofHom (g ≫ moduleProductπ M s).hom :=
    Classical.choose_spec (hf s)
  refine ⟨moduleProductCochainLift M t, ?_⟩
  apply complexFanCochain_hom_ext (fun s => (M s).X)
    (fun s => (moduleProductπ M s).hom) (moduleProductUnderlyingIsLimit M)
  intro s
  rw [← δ_comp_ofHom, moduleProductCochainLift_π, ht]
  simp only [Mod_.comp_hom', Cochain.sub_comp, Cochain.ofHom_comp]

theorem moduleProduct_homotopic_zero (f : N ⟶ moduleProduct M)
    (hf : ∀ s, ModuleHomotopic (f ≫ moduleProductπ M s) 0) : ModuleHomotopic f 0 := by
  let t (s : S) : aLinearCochains N (M s) (-1) := Classical.choose (hf s)
  have ht (s : S) : δ (-1) 0 (t s).val =
      Cochain.ofHom (f ≫ moduleProductπ M s).hom - Cochain.ofHom (0 : N ⟶ M s).hom :=
    Classical.choose_spec (hf s)
  refine ⟨moduleProductCochainLift M t, ?_⟩
  apply complexFanCochain_hom_ext (fun s => (M s).X)
    (fun s => (moduleProductπ M s).hom) (moduleProductUnderlyingIsLimit M)
  intro s
  rw [← δ_comp_ofHom, moduleProductCochainLift_π, ht]
  simp only [Mod_.comp_hom', leftModule_zero_hom, Cochain.ofHom_zero,
    sub_zero, Cochain.ofHom_comp]

end DGAlgebra

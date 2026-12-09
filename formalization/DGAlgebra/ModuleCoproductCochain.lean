import DGAlgebra.ModuleCoproducts
import DGAlgebra.ModuleCochainComponents

/-! Homogeneous maps out of a coproduct of DG modules. -/

universe u
open CategoryTheory HomologicalComplex MonoidalCategory Limits
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {S : Type u}

def complexCoproductComponentDesc (K : S → Complex.{u,u} R) (i : ℤ)
    {Y : ModuleCat.{u} R} (f : ∀ s, (K s).X i ⟶ Y) : (∐ K).X i ⟶ Y :=
  (complexCoproductComponentIsColimit K i).desc (Cofan.mk Y f)

@[reassoc]
theorem complexCoproduct_ι_componentDesc (K : S → Complex.{u,u} R) (i : ℤ)
    {Y : ModuleCat.{u} R} (f : ∀ s, (K s).X i ⟶ Y) (s : S) :
    (Sigma.ι K s).f i ≫ complexCoproductComponentDesc K i f = f s :=
  Cofan.IsColimit.inj_desc _ (complexCoproductComponentIsColimit K i) s

def complexCoproductCochainDesc (K : S → Complex.{u,u} R) {N : Complex.{u,u} R}
    {n : ℤ} (f : ∀ s, Cochain (K s) N n) : Cochain (∐ K) N n :=
  Cochain.mk fun p q hpq => complexCoproductComponentDesc K p (fun s => (f s).v p q hpq)

theorem complexCoproductCochainDesc_ι (K : S → Complex.{u,u} R) {N : Complex.{u,u} R}
    {n : ℤ} (f : ∀ s, Cochain (K s) N n) (s : S) :
    (Cochain.ofHom (Sigma.ι K s)).comp (complexCoproductCochainDesc K f) (zero_add n) = f s := by
  apply Cochain.ext
  intro p q hpq
  simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    complexCoproductCochainDesc, Cochain.mk_v, complexCoproduct_ι_componentDesc]

theorem complexCoproductCochain_hom_ext (K : S → Complex.{u,u} R) {N : Complex.{u,u} R}
    {n : ℤ} {f g : Cochain (∐ K) N n}
    (h : ∀ s, (Cochain.ofHom (Sigma.ι K s)).comp f (zero_add n) =
      (Cochain.ofHom (Sigma.ι K s)).comp g (zero_add n)) : f = g := by
  apply Cochain.ext
  intro p q hpq
  apply Cofan.IsColimit.hom_ext (complexCoproductComponentIsColimit K p)
  intro s
  simpa only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] using
    Cochain.congr_v (h s) p q hpq

theorem complexCoproductCochainDesc_δ (K : S → Complex.{u,u} R) {N : Complex.{u,u} R}
    {n m : ℤ} (f : ∀ s, Cochain (K s) N n) :
    δ n m (complexCoproductCochainDesc K f) =
      complexCoproductCochainDesc K (fun s => δ n m (f s)) := by
  apply complexCoproductCochain_hom_ext K
  intro s
  rw [← δ_ofHom_comp, complexCoproductCochainDesc_ι, complexCoproductCochainDesc_ι]

variable {A : Algebra R} (M : S → LeftModule A) {N : LeftModule A}

def moduleCoproductCochainDesc {n : ℤ} (f : ∀ s, aLinearCochains (M s) N n) :
    aLinearCochains (moduleCoproduct M) N n :=
  ⟨complexCoproductCochainDesc (fun s => (M s).X) (fun s => (f s).val), by
    apply (isALinear_iff_components _).2
    intro i j q h
    change actionComponent (moduleCoproductGradedAction M).toModule i j (i + j) rfl ≫ _ = _
    rw [GradedAction.actionComponent_toModule]
    change moduleCoproductComponent M i j (i + j) rfl ≫
      (complexCoproductCochainDesc (fun s => (M s).X) (fun s => (f s).val)).v
        (i + j) q (by omega) = _
    apply complexCoproductTensorLeft_hom_ext
    intro s
    simp only [Linear.comp_units_smul]
    rw [← Category.assoc, moduleCoproduct_ι_component]
    simp only [complexCoproductCochainDesc, Cochain.mk_v, Category.assoc]
    rw [complexCoproduct_ι_componentDesc, ← whiskerLeft_comp_assoc,
      complexCoproduct_ι_componentDesc]
    exact (isALinear_iff_components _).1 (f s).property i j q h⟩

theorem moduleCoproductCochainDesc_ι {n : ℤ} (f : ∀ s, aLinearCochains (M s) N n) (s : S) :
    (Cochain.ofHom (moduleCoproductι M s).hom).comp
      (moduleCoproductCochainDesc M f).val (zero_add n) = (f s).val :=
  complexCoproductCochainDesc_ι _ _ s

theorem moduleCoproductCochainDesc_δ {n m : ℤ} (f : ∀ s, aLinearCochains (M s) N n) :
    δ n m (moduleCoproductCochainDesc M f).val =
      (moduleCoproductCochainDesc M (fun s => moduleHomDifferential (M s) N n m (f s))).val :=
  complexCoproductCochainDesc_δ _ _

end DGAlgebra

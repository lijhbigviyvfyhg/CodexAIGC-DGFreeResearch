import DGAlgebra.ModuleCoproductCochain
import DGAlgebra.ModuleResolvingSubcategory

/-! Coproducts of K-projective DG modules are K-projective. -/

universe u
open CategoryTheory HomologicalComplex MonoidalCategory Limits
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {S : Type u}
  (M : S → LeftModule A) {N : LeftModule A}

theorem moduleCoproduct_homotopic_zero (f : moduleCoproduct M ⟶ N)
    (hf : ∀ s, ModuleHomotopic (moduleCoproductι M s ≫ f) 0) : ModuleHomotopic f 0 := by
  let t (s : S) : aLinearCochains (M s) N (-1) := Classical.choose (hf s)
  have ht (s : S) : δ (-1) 0 (t s).val =
      Cochain.ofHom (moduleCoproductι M s ≫ f).hom - Cochain.ofHom (0 : M s ⟶ N).hom :=
    Classical.choose_spec (hf s)
  refine ⟨moduleCoproductCochainDesc M t, ?_⟩
  apply complexCoproductCochain_hom_ext (fun s => (M s).X)
  intro s
  have hi := moduleCoproductCochainDesc_ι M t s
  change (Cochain.ofHom (Sigma.ι (fun s => (M s).X) s)).comp
    (moduleCoproductCochainDesc M t).val (zero_add (-1)) = (t s).val at hi
  rw [← δ_ofHom_comp, hi, ht]
  simp only [Mod_.comp_hom', leftModule_zero_hom, Cochain.ofHom_zero,
    sub_zero, Cochain.ofHom_comp]
  rfl

theorem isKProjective_moduleCoproduct (hM : ∀ s, IsKProjective (M s)) :
    IsKProjective (moduleCoproduct M) := by
  apply (isKProjective_iff _).2
  rintro ⟨N⟩ hN
  apply subsingleton_of_forall_eq 0
  intro f
  obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
  have hf (s : S) : ModuleHomotopic (moduleCoproductι M s ≫ f) 0 := by
    haveI : Subsingleton ((toModuleHomotopy A).obj (M s) ⟶ (toModuleHomotopy A).obj N) :=
      (isKProjective_iff (M s)).1 (hM s) _ hN
    exact (toModuleHomotopy_map_eq_iff A _ _).1 (Subsingleton.elim _ _)
  simpa only [Functor.map_zero] using
    (toModuleHomotopy_map_eq_iff A f 0).2 (moduleCoproduct_homotopic_zero M f hf)

theorem isKProjective_coproduct (hM : ∀ s, IsKProjective (M s)) : IsKProjective (∐ M) := by
  let e : moduleCoproduct M ≅ ∐ M :=
    (moduleCoproductIsColimit M).coconePointUniqueUpToIso (coproductIsCoproduct M)
  apply (isKProjective_iff _).2
  exact (homotopyKProjective A).prop_of_iso ((toModuleHomotopy A).mapIso e)
    ((isKProjective_iff _).1 (isKProjective_moduleCoproduct M hM))

theorem isKProjective_cone {P Q : LeftModule A} (f : P ⟶ Q)
    (hP : IsKProjective P) (hQ : IsKProjective Q) : IsKProjective (moduleCone f) := by
  apply (isKProjective_iff _).2
  exact (homotopyKProjective A).ext_of_isTriangulatedClosed₃
    (homotopyStandardTriangle f) (moduleStandardTriangle_distinguished f)
    ((isKProjective_iff _).1 hP) ((isKProjective_iff _).1 hQ)

abbrev moduleSequenceSum (P : ℕ → LeftModule A) : LeftModule A :=
  moduleCoproduct (fun n : ULift.{u} ℕ => P n.down)

def moduleSequenceι (P : ℕ → LeftModule A) (n : ℕ) : P n ⟶ moduleSequenceSum P :=
  moduleCoproductι (fun n : ULift.{u} ℕ => P n.down) ⟨n⟩

def moduleSequenceShift (P : ℕ → LeftModule A) (f : ∀ n, P n ⟶ P (n + 1)) :
    moduleSequenceSum P ⟶ moduleSequenceSum P :=
  moduleCoproductDesc (fun n : ULift.{u} ℕ => P n.down)
    (fun n => f n.down ≫ moduleSequenceι P (n.down + 1))

@[simp, reassoc]
theorem moduleSequenceShift_ι (P : ℕ → LeftModule A) (f : ∀ n, P n ⟶ P (n + 1)) (n : ℕ) :
    moduleSequenceι P n ≫ moduleSequenceShift P f = f n ≫ moduleSequenceι P (n + 1) :=
  moduleCoproductι_desc (fun n : ULift.{u} ℕ => P n.down) _ ⟨n⟩

def moduleTelescope (P : ℕ → LeftModule A) (f : ∀ n, P n ⟶ P (n + 1)) : LeftModule A :=
  moduleCone (𝟙 (moduleSequenceSum P) - moduleSequenceShift P f)

theorem isKProjective_moduleTelescope (P : ℕ → LeftModule A) (f : ∀ n, P n ⟶ P (n + 1))
    (hP : ∀ n, IsKProjective (P n)) : IsKProjective (moduleTelescope P f) :=
  isKProjective_cone _
    (isKProjective_moduleCoproduct (fun n : ULift.{u} ℕ => P n.down) (fun n => hP n.down))
    (isKProjective_moduleCoproduct (fun n : ULift.{u} ℕ => P n.down) (fun n => hP n.down))

end DGAlgebra

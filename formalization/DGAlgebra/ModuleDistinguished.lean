import DGAlgebra.ModuleConeContractible
import DGAlgebra.ModuleStandardTriangle
import DGAlgebra.ModuleAdditive
import DGAlgebra.ModuleConeHomotopyFunctor

/-! Distinguished DG-module triangles by isomorphism closure of the book's standard triangles.
The rotation and octahedral axioms are separate obligations. -/

universe u

open CategoryTheory Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

def homotopyConeIdTriangleIso (M : LeftModule A) :
    homotopyStandardTriangle (𝟙 M) ≅ contractibleTriangle ((toModuleHomotopy A).obj M) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (homotopyConeIdIsoZero M)
    (by simp [homotopyStandardTriangle, moduleStandardTriangle, Functor.mapTriangle])
    (by exact (isZero_zero (ModuleHomotopyCategory A)).eq_of_tgt _ _)
    (by exact (homotopyConeId_isZero M).eq_of_src _ _)

def moduleDistinguishedTriangles (A : Algebra R) : Set (Triangle (ModuleHomotopyCategory A)) :=
  fun T => ∃ (M N : LeftModule A) (f : M ⟶ N), Nonempty (T ≅ homotopyStandardTriangle f)

theorem moduleStandardTriangle_distinguished {M N : LeftModule A} (f : M ⟶ N) :
    homotopyStandardTriangle f ∈ moduleDistinguishedTriangles A :=
  ⟨M, N, f, ⟨Iso.refl _⟩⟩

theorem moduleDistinguished_isomorphic {T₁ T₂ : Triangle (ModuleHomotopyCategory A)}
    (h : T₁ ∈ moduleDistinguishedTriangles A) (e : T₂ ≅ T₁) :
    T₂ ∈ moduleDistinguishedTriangles A := by
  obtain ⟨M, N, f, ⟨e'⟩⟩ := h
  exact ⟨M, N, f, ⟨e ≪≫ e'⟩⟩

theorem moduleContractible_distinguished (X : ModuleHomotopyCategory A) :
    contractibleTriangle X ∈ moduleDistinguishedTriangles A := by
  rcases X with ⟨M⟩
  exact ⟨M, M, 𝟙 M, ⟨(homotopyConeIdTriangleIso M).symm⟩⟩

theorem moduleDistinguished_cocone {X Y : ModuleHomotopyCategory A} (f : X ⟶ Y) :
    ∃ (Z : ModuleHomotopyCategory A) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ moduleDistinguishedTriangles A := by
  rcases X with ⟨M⟩
  rcases Y with ⟨N⟩
  obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
  let T := homotopyStandardTriangle f
  exact ⟨T.obj₃, T.mor₂, T.mor₃, M, N, f, ⟨Iso.refl _⟩⟩

theorem moduleDistinguished_complete_map (T₁ T₂ : Triangle (ModuleHomotopyCategory A))
    (h₁ : T₁ ∈ moduleDistinguishedTriangles A) (h₂ : T₂ ∈ moduleDistinguishedTriangles A)
    (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂)
    (w : T₁.mor₁ ≫ b = a ≫ T₂.mor₁) :
    ∃ c : T₁.obj₃ ⟶ T₂.obj₃,
      T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ T₂.mor₃ := by
  obtain ⟨M₁, N₁, f₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨M₂, N₂, f₂, ⟨e₂⟩⟩ := h₂
  let a' := e₁.inv.hom₁ ≫ a ≫ e₂.hom.hom₁
  let b' := e₁.inv.hom₂ ≫ b ≫ e₂.hom.hom₂
  have w' : (toModuleHomotopy A).map f₁ ≫ b' = a' ≫ (toModuleHomotopy A).map f₂ := by
    change (homotopyStandardTriangle f₁).mor₁ ≫ (e₁.inv.hom₂ ≫ b ≫ e₂.hom.hom₂) =
      (e₁.inv.hom₁ ≫ a ≫ e₂.hom.hom₁) ≫ (homotopyStandardTriangle f₂).mor₁
    simp only [Category.assoc]
    rw [reassoc_of% e₁.inv.comm₁, reassoc_of% w, e₂.hom.comm₁]
  obtain ⟨c', hc₂, hc₃⟩ := homotopyStandardTriangle_complete_map f₁ f₂ a' b' w'
  let γ' : homotopyStandardTriangle f₁ ⟶ homotopyStandardTriangle f₂ :=
    Triangle.homMk _ _ a' b' c' w' hc₂ hc₃
  let γ : T₁ ⟶ T₂ := e₁.hom ≫ γ' ≫ e₂.inv
  have hγ₁ : γ.hom₁ = a := by simp [γ, γ', a', Category.assoc]
  have hγ₂ : γ.hom₂ = b := by simp [γ, γ', b', Category.assoc]
  exact ⟨γ.hom₃, by simpa only [hγ₂] using γ.comm₂, by simpa only [hγ₁] using γ.comm₃⟩

end DGAlgebra

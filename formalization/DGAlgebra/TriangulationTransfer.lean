import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.CategoryTheory.Triangulated.Functor

/-! Pulling a triangulation back along a fully faithful essentially surjective shifted functor. -/

universe u₁ u₂ v₁ v₂

open CategoryTheory Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

noncomputable section

namespace DGAlgebra.TriangulationTransfer

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : C ⥤ D) [F.Full] [F.Faithful] [F.EssSurj] [F.Additive] [F.CommShift ℤ]

def distinguishedTriangles : Set (Triangle C) :=
  fun T => F.mapTriangle.obj T ∈ distTriang D

def contractibleIso (X : C) :
    F.mapTriangle.obj (contractibleTriangle X) ≅ contractibleTriangle (F.obj X) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) F.mapZeroObject
    (by simp [contractibleTriangle, Functor.mapTriangle])
    (by simp [contractibleTriangle, Functor.mapTriangle])
    (by simp [contractibleTriangle, Functor.mapTriangle])

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [F.Faithful] [F.Additive] in
theorem distinguished_cocone {X Y : C} (f : X ⟶ Y) :
    ∃ (Z : C) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distinguishedTriangles F := by
  obtain ⟨Z', g', h', hT⟩ := distinguished_cocone_triangle (F.map f)
  let Z := F.objPreimage Z'
  let e : F.obj Z ≅ Z' := F.objObjPreimageIso Z'
  let g : Y ⟶ Z := F.preimage (g' ≫ e.inv)
  let h : Z ⟶ X⟦(1 : ℤ)⟧ := F.preimage (e.hom ≫ h' ≫ (F.commShiftIso (1 : ℤ)).inv.app X)
  refine ⟨Z, g, h, isomorphic_distinguished _ hT _ ?_⟩
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_
  · simp [Functor.mapTriangle]
  · simp [Functor.mapTriangle, g]
  · simp [Functor.mapTriangle, h]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [F.Full] [F.Faithful] [F.EssSurj] in
theorem distinguished_rotate (T : Triangle C) :
    T ∈ distinguishedTriangles F ↔ T.rotate ∈ distinguishedTriangles F := by
  change (F.mapTriangle.obj T ∈ distTriang D) ↔ (F.mapTriangle.obj T.rotate ∈ distTriang D)
  exact (rotate_distinguished_triangle _).trans
    (distinguished_iff_of_iso (F.mapTriangleRotateIso.app T))

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [F.EssSurj] [F.Additive] in
theorem distinguished_complete_map (T₁ T₂ : Triangle C)
    (h₁ : T₁ ∈ distinguishedTriangles F) (h₂ : T₂ ∈ distinguishedTriangles F)
    (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂)
    (w : T₁.mor₁ ≫ b = a ≫ T₂.mor₁) :
    ∃ c : T₁.obj₃ ⟶ T₂.obj₃,
      T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ T₂.mor₃ := by
  have w' : (F.mapTriangle.obj T₁).mor₁ ≫ F.map b =
      F.map a ≫ (F.mapTriangle.obj T₂).mor₁ := by
    change F.map T₁.mor₁ ≫ F.map b = F.map a ≫ F.map T₂.mor₁
    rw [← Functor.map_comp, ← Functor.map_comp, w]
  let γ := completeDistinguishedTriangleMorphism (F.mapTriangle.obj T₁)
    (F.mapTriangle.obj T₂) h₁ h₂ (F.map a) (F.map b) w'
  let γ' : T₁ ⟶ T₂ := F.mapTriangle.preimage γ
  have h₁' : γ'.hom₁ = a := by
    apply F.map_injective
    exact congrArg (fun k => k.hom₁) (F.mapTriangle.map_preimage γ)
  have h₂' : γ'.hom₂ = b := by
    apply F.map_injective
    exact congrArg (fun k => k.hom₂) (F.mapTriangle.map_preimage γ)
  exact ⟨γ'.hom₃, by simpa only [h₂'] using γ'.comm₂, by simpa only [h₁'] using γ'.comm₃⟩

def pretriangulated : Pretriangulated C where
  distinguishedTriangles := distinguishedTriangles F
  isomorphic_distinguished _ h _ e := isomorphic_distinguished _ h _ (F.mapTriangle.mapIso e)
  contractible_distinguished X := isomorphic_distinguished _ (contractible_distinguished (F.obj X)) _
    (contractibleIso F X)
  distinguished_cocone_triangle := distinguished_cocone F
  rotate_distinguished_triangle := distinguished_rotate F
  complete_distinguished_triangle_morphism := distinguished_complete_map F

def isTriangulated_functor :
    letI : Pretriangulated C := pretriangulated F
    F.IsTriangulated :=
  letI : Pretriangulated C := pretriangulated F
  ⟨fun _ hT => hT⟩

def isTriangulated [IsTriangulated D] :
    letI : Pretriangulated C := pretriangulated F
    IsTriangulated C := by
  letI : Pretriangulated C := pretriangulated F
  apply IsTriangulated.mk
  intro X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃ comm v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃
  have commD : F.map u₁₂ ≫ F.map u₂₃ = F.map u₁₃ := by rw [← F.map_comp, comm]
  let H := Triangulated.someOctahedron commD h₁₂ h₂₃ h₁₃
  refine ⟨Triangulated.Octahedron.mk (F.preimage H.m₁) (F.preimage H.m₃) ?_ ?_ ?_ ?_ ?_⟩
  · apply F.map_injective
    simpa only [Functor.map_comp, Functor.map_preimage] using H.comm₁
  · apply F.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    apply (cancel_mono ((F.commShiftIso (1 : ℤ)).hom.app X₁)).1
    simpa only [Category.assoc] using H.comm₂
  · apply F.map_injective
    simpa only [Functor.map_comp, Functor.map_preimage] using H.comm₃
  · apply F.map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage]
    apply (cancel_mono ((F.commShiftIso (1 : ℤ)).hom.app X₂)).1
    rw [Category.assoc, Functor.commShiftIso_hom_naturality]
    simpa only [Category.assoc] using H.comm₄
  · change F.mapTriangle.obj
      (Triangle.mk (F.preimage H.m₁) (F.preimage H.m₃) (w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧')) ∈ distTriang D
    refine isomorphic_distinguished _ H.mem _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · simp [Functor.mapTriangle]
    · simp [Functor.mapTriangle]
    · dsimp [Functor.mapTriangle]
      simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
        Functor.map_comp, Category.assoc]
      rw [Functor.commShiftIso_hom_naturality]

end DGAlgebra.TriangulationTransfer

import DGAlgebra.ModuleTensorHom

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

@[reassoc]
theorem ιTensorObj_associator_hom' (K L S : Complex.{u, u} R)
    (i j k p12 p23 q : ℤ) (h12 : i + j = p12) (h23 : j + k = p23)
    (h : p12 + k = q) :
    (ιTensorObj K L i j p12 h12 ▷ S.X k) ≫
        ιTensorObj (K ⊗ L) S p12 k q h ≫ (α_ K L S).hom.f q =
      (α_ (K.X i) (L.X j) (S.X k)).hom ≫
        (K.X i ◁ ιTensorObj L S j k p23 h23) ≫
          ιTensorObj K (L ⊗ S) i p23 q (by omega) := by
  subst p12
  subst p23
  exact ιTensorObj_associator_hom K L S i j k q h

@[reassoc]
theorem ιTensorObj_whiskerRight_f {K K' : Complex.{u, u} R} (f : K ⟶ K')
    (L : Complex.{u, u} R) (i j q : ℤ) (h : i + j = q) :
    ιTensorObj K L i j q h ≫ (f ▷ L).f q =
      (f.f i ▷ L.X j) ≫ ιTensorObj K' L i j q h := by
  change ιTensorObj K L i j q h ≫ (mapBifunctorMap f (𝟙 L) _ _).f q = _
  rw [ι_mapBifunctorMap]
  simp

@[reassoc]
theorem ιTensorObj_whiskerLeft_f (K : Complex.{u, u} R) {L L' : Complex.{u, u} R}
    (g : L ⟶ L') (i j q : ℤ) (h : i + j = q) :
    ιTensorObj K L i j q h ≫ (K ◁ g).f q =
      (K.X i ◁ g.f j) ≫ ιTensorObj K L' i j q h := by
  change ιTensorObj K L i j q h ≫ (mapBifunctorMap (𝟙 K) g _ _).f q = _
  rw [ι_mapBifunctorMap]
  simp

theorem complexTensorTripleLeft_hom_ext (K L S : Complex.{u, u} R) (q : ℤ)
    {Z : ModuleCat R} {f g : ((K ⊗ L) ⊗ S).X q ⟶ Z}
    (hfg : ∀ (i j k : ℤ) (h : i + j + k = q),
      (ιTensorObj K L i j (i + j) rfl ▷ S.X k) ≫
          ιTensorObj (K ⊗ L) S (i + j) k q h ≫ f =
        (ιTensorObj K L i j (i + j) rfl ▷ S.X k) ≫
          ιTensorObj (K ⊗ L) S (i + j) k q h ≫ g) : f = g := by
  apply mapBifunctor₁₂.hom_ext (F₁₂ := curriedTensor (ModuleCat R))
    (G := curriedTensor (ModuleCat R)) (K₁ := K) (K₂ := L) (K₃ := S)
    (c₁₂ := ComplexShape.up ℤ) (c₄ := ComplexShape.up ℤ)
  intro i j k h
  change i + j + k = q at h
  rw [mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ i j k (i + j) q rfl h]
  exact hfg i j k h

theorem complexTensorTripleRight_hom_ext (K L S : Complex.{u, u} R) (q : ℤ)
    {Z : ModuleCat R} {f g : (K ⊗ (L ⊗ S)).X q ⟶ Z}
    (hfg : ∀ (i j k : ℤ) (h : i + j + k = q),
      (K.X i ◁ ιTensorObj L S j k (j + k) rfl) ≫
          ιTensorObj K (L ⊗ S) i (j + k) q (by omega) ≫ f =
        (K.X i ◁ ιTensorObj L S j k (j + k) rfl) ≫
          ιTensorObj K (L ⊗ S) i (j + k) q (by omega) ≫ g) : f = g := by
  apply mapBifunctor₂₃.hom_ext (F := curriedTensor (ModuleCat R))
    (G₂₃ := curriedTensor (ModuleCat R)) (K₁ := K) (K₂ := L) (K₃ := S)
    (c₁₂ := ComplexShape.up ℤ) (c₂₃ := ComplexShape.up ℤ) (c₄ := ComplexShape.up ℤ)
  intro i j k h
  change i + j + k = q at h
  rw [mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ i j k (j + k) q rfl (by
    change i + (j + k) = q
    omega)]
  exact hfg i j k h

end DGAlgebra

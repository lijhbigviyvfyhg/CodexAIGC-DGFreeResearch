import MaoLuBimod.EnvelopingRestrictions

namespace MaoLuBimod
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem envelopingLeftRight_product (A B : DGAlgebra.Algebra R) :
    ((envelopingLeftMap A B).hom ⊗ₘ (envelopingRightMap A B).hom) ≫
      μ[(enveloping A B).X]=𝟙 (A.X ⊗ B.X) := by
  change (((ρ_ A.X).inv ≫ A.X ◁ η[(opposite B).X]) ⊗ₘ
    ((λ_ (opposite B).X).inv ≫ η[A.X] ▷ (opposite B).X)) ≫
    (tensorμ A.X (opposite B).X A.X (opposite B).X ≫ (μ[A.X] ⊗ₘ μ[(opposite B).X]))=_
  rw [tensor_comp,Category.assoc]
  have hn : ((A.X ◁ η[(opposite B).X]) ⊗ₘ (η[A.X] ▷ (opposite B).X)) ≫
      tensorμ A.X (opposite B).X A.X (opposite B).X=
    tensorμ A.X (𝟙_ (DGAlgebra.Complex R)) (𝟙_ (DGAlgebra.Complex R)) (opposite B).X ≫
      ((A.X ◁ η[A.X]) ⊗ₘ (η[(opposite B).X] ▷ (opposite B).X)) := by
    simpa only [id_tensorHom,tensorHom_id] using
      tensorμ_natural (𝟙 A.X) η[(opposite B).X] η[A.X] (𝟙 (opposite B).X)
  rw [reassoc_of% hn,← tensor_comp,Mon_Class.mul_one,Mon_Class.one_mul]
  simp only [tensorμ,braiding_tensorUnit_left,whiskerLeft_comp,comp_whiskerRight]
  monoidal_coherence

theorem envelopingRightLeft_product (A B : DGAlgebra.Algebra R) :
    ((envelopingRightMap A B).hom ⊗ₘ (envelopingLeftMap A B).hom) ≫
      μ[(enveloping A B).X]=(β_ B.X A.X).hom := by
  change (((λ_ (opposite B).X).inv ≫ η[A.X] ▷ (opposite B).X) ⊗ₘ
    ((ρ_ A.X).inv ≫ A.X ◁ η[(opposite B).X])) ≫
    (tensorμ A.X (opposite B).X A.X (opposite B).X ≫ (μ[A.X] ⊗ₘ μ[(opposite B).X]))=_
  rw [tensor_comp,Category.assoc]
  have hn : ((η[A.X] ▷ (opposite B).X) ⊗ₘ (A.X ◁ η[(opposite B).X])) ≫
      tensorμ A.X (opposite B).X A.X (opposite B).X=
    tensorμ (𝟙_ (DGAlgebra.Complex R)) (opposite B).X A.X (𝟙_ (DGAlgebra.Complex R)) ≫
      ((η[A.X] ▷ A.X) ⊗ₘ ((opposite B).X ◁ η[(opposite B).X])) := by
    simpa only [id_tensorHom,tensorHom_id] using
      tensorμ_natural η[A.X] (𝟙 (opposite B).X) (𝟙 A.X) η[(opposite B).X]
  rw [reassoc_of% hn,← tensor_comp,Mon_Class.one_mul,Mon_Class.mul_one]
  dsimp only [tensorμ]
  monoidal

theorem envelopingLeftRight_tmul (A B : DGAlgebra.Algebra R)
    (i j q : ℤ) (h : i+j=q) (a : A.X.X i) (b : B.X.X j) :
    mulElem (enveloping A B) i j q h
      ((envelopingLeftMap A B).hom.f i a) ((envelopingRightMap A B).hom.f j b)=
      tmul A.X B.X i j q h a b := by
  have he := congrArg (fun f : A.X ⊗ B.X ⟶ (enveloping A B).X =>
    f.f q (tmul A.X B.X i j q h a b)) (envelopingLeftRight_product A B)
  change (μ[(enveloping A B).X]).f q
    (((envelopingLeftMap A B).hom ⊗ₘ (envelopingRightMap A B).hom).f q
      (tmul A.X B.X i j q h a b))=tmul A.X B.X i j q h a b at he
  have ht : ((envelopingLeftMap A B).hom ⊗ₘ (envelopingRightMap A B).hom).f q
      (tmul A.X B.X i j q h a b)=
    tmul (enveloping A B).X (enveloping A B).X i j q h
      ((envelopingLeftMap A B).hom.f i a) ((envelopingRightMap A B).hom.f j b) :=
    tmul_map (show A.X ⟶ (enveloping A B).X from (envelopingLeftMap A B).hom)
      (show B.X ⟶ (enveloping A B).X from (envelopingRightMap A B).hom) i j q h a b
  rw [ht] at he
  exact he

theorem envelopingRightLeft_tmul (A B : DGAlgebra.Algebra R)
    (i j q : ℤ) (h : i+j=q) (b : B.X.X i) (a : A.X.X j) :
    mulElem (enveloping A B) i j q h
      ((envelopingRightMap A B).hom.f i b) ((envelopingLeftMap A B).hom.f j a)=
      (i*j).negOnePow • tmul A.X B.X j i q (by omega) a b := by
  have he := congrArg (fun f : B.X ⊗ A.X ⟶ (enveloping A B).X =>
    f.f q (tmul B.X A.X i j q h b a)) (envelopingRightLeft_product A B)
  change (μ[(enveloping A B).X]).f q
    (((envelopingRightMap A B).hom ⊗ₘ (envelopingLeftMap A B).hom).f q
      (tmul B.X A.X i j q h b a))=(braidMap B.X A.X).f q (tmul B.X A.X i j q h b a) at he
  have ht : ((envelopingRightMap A B).hom ⊗ₘ (envelopingLeftMap A B).hom).f q
      (tmul B.X A.X i j q h b a)=
    tmul (enveloping A B).X (enveloping A B).X i j q h
      ((envelopingRightMap A B).hom.f i b) ((envelopingLeftMap A B).hom.f j a) :=
    tmul_map (show B.X ⟶ (enveloping A B).X from (envelopingRightMap A B).hom)
      (show A.X ⟶ (enveloping A B).X from (envelopingLeftMap A B).hom) i j q h b a
  rw [ht,braidMap_tmul] at he
  exact he

end
end MaoLuBimod

import MaoLuCompact.FiniteElements

namespace MaoLuCompact
open CategoryTheory HomologicalComplex Limits DGAlgebra MaoLuDual
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R} {I : Type u}

def moduleProjection (M : I → LeftModule A) (i : I) : moduleCoproduct M ⟶ M i := by
  classical
  exact moduleCoproductDesc M (fun j => if h : j=i then eqToHom (congrArg M h) else 0)

theorem moduleι_projection_self (M : I → LeftModule A) (i : I) :
    moduleCoproductι M i ≫ moduleProjection M i=𝟙 (M i) := by
  classical
  rw [moduleProjection,moduleCoproductι_desc]
  simp

theorem moduleι_projection_other (M : I → LeftModule A) (i j : I) (h : i≠j) :
    moduleCoproductι M i ≫ moduleProjection M j=0 := by
  classical
  rw [moduleProjection,moduleCoproductι_desc,dif_neg h]

theorem module_component_finite (M : I → LeftModule A) (q : ℤ) (x : (moduleCoproduct M).X.X q) :
    ∃ support : Finset I, ∀ t : Finset I, support ⊆ t →
      ∑ i ∈ t, (moduleCoproductι M i).hom.f q ((moduleProjection M i).hom.f q x)=x := by
  let c : Cofan (fun i => (M i).X.X q) :=
    Cofan.mk ((moduleCoproduct M).X.X q) (fun i => (moduleCoproductι M i).hom.f q)
  have hc : IsColimit c := complexCoproductComponentIsColimit (fun i => (M i).X) q
  exact cofan_element_finite _ c hc (fun i => (moduleProjection M i).hom.f q)
    (fun i => congrArg (fun f : M i ⟶ M i => f.hom.f q) (moduleι_projection_self M i))
    (fun i j h => congrArg (fun f : M i ⟶ M j => f.hom.f q) (moduleι_projection_other M i j h)) x

def moduleMapEvaluation (P N : LeftModule A) (q : ℤ) (x : P.X.X q) : (P ⟶ N) →+ N.X.X q where
  toFun f := f.hom.f q x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem finiteCell_hom_ext {n : ℕ} (S : FiniteCellData A n) {N : LeftModule A}
    (f g : S.source ⟶ N)
    (h : ∀ j : Fin n, f.hom.f 0 (regularVectorBasis A n j)=g.hom.f 0 (regularVectorBasis A n j)) : f=g := by
  apply Mod_.hom_ext
  apply Cochain.ofHom_injective
  have he : (strictMapToModuleCocycle f).val=(strictMapToModuleCocycle g).val := by
    apply (S.homBasisEquiv N 0).injective
    funext j
    exact h j
  exact congrArg Subtype.val he

theorem finiteCell_strict_finite_support {n : ℕ} (S : FiniteCellData A n)
    (M : I → LeftModule A) (f : S.source ⟶ moduleCoproduct M) :
    ∃ support : Finset I, f=∑ i ∈ support, (f ≫ moduleProjection M i) ≫ moduleCoproductι M i := by
  classical
  choose t ht using fun j : Fin n =>
    module_component_finite M 0 (f.hom.f 0 (regularVectorBasis A n j))
  let support : Finset I := Finset.univ.biUnion t
  have hsub (j : Fin n) : t j ⊆ support := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hi⟩
  refine ⟨support,?_⟩
  apply finiteCell_hom_ext S
  intro j
  change f.hom.f 0 (regularVectorBasis A n j)=
    moduleMapEvaluation S.source (moduleCoproduct M) 0 (regularVectorBasis A n j)
      (∑ i ∈ support, (f ≫ moduleProjection M i) ≫ moduleCoproductι M i)
  rw [map_sum]
  exact (ht j support (hsub j)).symm

end
end MaoLuCompact

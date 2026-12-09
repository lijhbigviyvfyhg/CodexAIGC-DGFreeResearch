import MaoLuBimod.EnvelopingProducts

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 200000

/-- Maps out of two tensor factors are determined by pairs of pure tensors. -/
theorem tensor_pair_hom_ext {K L T : DGAlgebra.Complex.{u,u} R}
    {f g : (K ⊗ L) ⊗ (K ⊗ L) ⟶ T}
    (ht : ∀ (i j k l q : ℤ) (h : i+j+(k+l)=q)
      (a : K.X i) (b : L.X j) (c : K.X k) (d : L.X l),
      f.f q (tmul (K ⊗ L) (K ⊗ L) (i+j) (k+l) q h
        (tmul K L i j (i+j) rfl a b) (tmul K L k l (k+l) rfl c d)) =
      g.f q (tmul (K ⊗ L) (K ⊗ L) (i+j) (k+l) q h
        (tmul K L i j (i+j) rfl a b) (tmul K L k l (k+l) rfl c d))) : f=g := by
  refine tensor_hom_ext (K:=K ⊗ L) (L:=K ⊗ L) (N:=T) (f:=f) (g:=g) ?_
  intro p s q h x y
  let F := TensorProduct.curry ((f.f q).hom.comp
    (ιTensorObj (K ⊗ L) (K ⊗ L) p s q h).hom)
  let G := TensorProduct.curry ((g.f q).hom.comp
    (ιTensorObj (K ⊗ L) (K ⊗ L) p s q h).hom)
  have he : F=G := by
    apply tensor_component_ext
    intro i j hij a b
    apply tensor_component_ext
    intro k l hkl c d
    have ep : p=i+j := hij.symm
    have es : s=k+l := hkl.symm
    cases ep
    cases es
    exact ht i j k l q h a b c d
  exact congrArg (fun t : (K ⊗ L).X p →ₗ[R] (K ⊗ L).X s →ₗ[R] T.X q => t x y) he

end
end MaoLuDual

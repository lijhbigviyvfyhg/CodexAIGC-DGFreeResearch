import MaoLuExplicitLifts.SemilinearInverses
import MaoLuScalarSupport.ModuleRestrictionCochain

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory DGAlgebra
noncomputable section
variable {R : Type} [CommRing R] {D E : DGData R} {n m : ℕ}

def semilinearComponent (G : F R n →ₗ[R] F R m)
    (hG : ∀ q v, ZVectorDegree q v → ZVectorDegree q (G v)) (q : ℤ) :
    zVectorPiece R n q →ₗ[R] zVectorPiece R m q where
  toFun v := ⟨G v.val, hG q v.val v.property⟩
  map_add' v w := Subtype.ext (map_add G v.val w.val)
  map_smul' c v := Subtype.ext (map_smul G c v.val)

def semilinearComplexMap (S : FiniteSemiFree D n) (T : FiniteSemiFree E m)
    (G : F R n →ₗ[R] F R m)
    (hG : ∀ q v, ZVectorDegree q v → ZVectorDegree q (G v))
    (hd : ∀ v, T.delta (G v) = G (S.delta v)) : vectorComplex S ⟶ vectorComplex T where
  f q := ModuleCat.ofHom (semilinearComponent G hG q)
  comm' i j h := by
    change i+1=j at h
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ((vectorComplex T).d i (i+1) (semilinearComponent G hG i v)).val =
      G (((vectorComplex S).d i (i+1) v).val)
    rw [vectorComplex_d, vectorComplex_d]
    exact hd v.val

def semilinearModuleMap (S : FiniteSemiFree D n) (T : FiniteSemiFree E m)
    (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i))) (hdf : ∀ x, E.d (f x) = f (D.d x))
    (G : F R n →ₗ[R] F R m)
    (hG : ∀ q v, ZVectorDegree q v → ZVectorDegree q (G v))
    (hd : ∀ v, T.delta (G v) = G (S.delta v))
    (hs : ∀ a v, G (a • v) = f a • G v) :
    vectorModule S ⟶ (restrictScalars (homogeneousDGMap D E f hf hdf)).obj (vectorModule T) :=
  Mod_.Hom.mk' (semilinearComplexMap S T G hG hd) (by
    exact ((isModHom_iff_actionComponent
      (M := vectorModule S)
      (N := (restrictScalars (homogeneousDGMap D E f hf hdf)).obj (vectorModule T)) _).2 (by
      intro i j q h
      rw [restrictScalars_actionComponent, vector_actionComponent, vector_actionComponent]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro a v
      apply Subtype.ext
      change G (a.val • v.val) = f a.val • G v.val
      exact hs a.val v.val)).smul_hom)

def semilinearPieceEquiv (G : F R n ≃ₗ[R] F R m)
    (hG : ∀ q v, ZVectorDegree q v → ZVectorDegree q (G v))
    (hI : ∀ q v, ZVectorDegree q v → ZVectorDegree q (G.symm v)) (q : ℤ) :
    zVectorPiece R n q ≃ₗ[R] zVectorPiece R m q where
  toFun v := ⟨G v.val, hG q v.val v.property⟩
  invFun v := ⟨G.symm v.val, hI q v.val v.property⟩
  map_add' v w := Subtype.ext (map_add G v.val w.val)
  map_smul' c v := Subtype.ext (map_smul G c v.val)
  left_inv v := Subtype.ext (G.symm_apply_apply v.val)
  right_inv v := Subtype.ext (G.apply_symm_apply v.val)

def semilinearModuleIso (S : FiniteSemiFree D n) (T : FiniteSemiFree E m)
    (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i))) (hdf : ∀ x, E.d (f x) = f (D.d x))
    (G : F R n ≃ₗ[R] F R m)
    (hG : ∀ q v, ZVectorDegree q v → ZVectorDegree q (G v))
    (hI : ∀ q v, ZVectorDegree q v → ZVectorDegree q (G.symm v))
    (hd : ∀ v, T.delta (G v) = G (S.delta v))
    (hs : ∀ a v, G (a • v) = f a • G v) :
    vectorModule S ≅ (restrictScalars (homogeneousDGMap D E f hf hdf)).obj (vectorModule T) := by
  let g := semilinearModuleMap S T f hf hdf G.toLinearMap hG hd hs
  letI (q : ℤ) : IsIso (g.hom.f q) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (semilinearPieceEquiv G hG hI q).bijective
  letI : IsIso g.hom := HomologicalComplex.Hom.isIso_of_components g.hom
  exact InternalModule.isoOfUnderlyingIsIso g

end
end MaoLuExplicitLifts

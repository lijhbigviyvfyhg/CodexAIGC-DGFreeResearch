import DGAlgebra.ModuleConeDesc

/-! Homogeneous A-linear maps out of a cone and their differential. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M N I : LeftModule A}

theorem moduleConeDescCochain_inl {m n : ℤ} (f : M ⟶ N)
    (α : aLinearCochains M I m) (β : aLinearCochains N I n) (h : m + 1 = n) :
    moduleCochainComp (moduleConeInlCochain f) (moduleConeDescCochain f α β h) (by omega) = α := by
  apply Subtype.ext
  exact mappingCone.inl_descCochain f.hom α.val β.val h

theorem moduleConeDescCochain_inr {m n : ℤ} (f : M ⟶ N)
    (α : aLinearCochains M I m) (β : aLinearCochains N I n) (h : m + 1 = n) :
    moduleCochainComp (strictMapToModuleCocycle (moduleConeInr f)).val
      (moduleConeDescCochain f α β h) (zero_add n) = β := by
  apply Subtype.ext
  exact mappingCone.inr_descCochain f.hom α.val β.val h

theorem moduleConeDescCochain_decomposition {m n : ℤ} (f : M ⟶ N)
    (h : m + 1 = n) (z : aLinearCochains (moduleCone f) I n) :
    moduleConeDescCochain f (moduleCochainComp (moduleConeInlCochain f) z (by omega))
      (moduleCochainComp (strictMapToModuleCocycle (moduleConeInr f)).val z (zero_add n)) h = z := by
  apply Subtype.ext
  apply (mappingCone.ext_cochain_from_iff f.hom m n h).2
  constructor
  · exact mappingCone.inl_descCochain f.hom _ _ h
  · exact mappingCone.inr_descCochain f.hom _ _ h

def moduleConeFromCochainLinearEquiv (f : M ⟶ N) (I : LeftModule A)
    (m n : ℤ) (h : m + 1 = n) :
    aLinearCochains (moduleCone f) I n ≃ₗ[R]
      aLinearCochains M I m × aLinearCochains N I n where
  toFun z := ⟨moduleCochainComp (moduleConeInlCochain f) z (by omega),
    moduleCochainComp (strictMapToModuleCocycle (moduleConeInr f)).val z (zero_add n)⟩
  invFun z := moduleConeDescCochain f z.1 z.2 h
  left_inv z := moduleConeDescCochain_decomposition f h z
  right_inv z := Prod.ext (moduleConeDescCochain_inl f z.1 z.2 h)
    (moduleConeDescCochain_inr f z.1 z.2 h)
  map_add' z w := by
    apply Prod.ext <;> apply Subtype.ext
    · exact Cochain.comp_add _ z.val w.val (by omega)
    · exact Cochain.comp_add _ z.val w.val (zero_add n)
  map_smul' r z := by
    apply Prod.ext <;> apply Subtype.ext
    · exact Cochain.comp_smul _ r z.val (by omega)
    · exact Cochain.comp_smul _ r z.val (zero_add n)

theorem moduleConeDescCochain_δ {m n : ℤ} (f : M ⟶ N)
    (α : aLinearCochains M I m) (β : aLinearCochains N I n) (h : m + 1 = n) :
    moduleHomDifferential (moduleCone f) I n (n + 1) (moduleConeDescCochain f α β h) =
      moduleConeDescCochain f
        (moduleHomDifferential M I m n α + (n + 1).negOnePow •
          moduleCochainComp (strictMapToModuleCocycle f).val β (zero_add n))
        (moduleHomDifferential N I n (n + 1) β) rfl := by
  apply Subtype.ext
  exact mappingCone.δ_descCochain f.hom α.val β.val h (n + 1) rfl

theorem moduleConeFromCochainLinearEquiv_desc {m n : ℤ} (f : M ⟶ N)
    (α : aLinearCochains M I m) (β : aLinearCochains N I n) (h : m + 1 = n) :
    moduleConeFromCochainLinearEquiv f I m n h (moduleConeDescCochain f α β h) = (α, β) :=
  (moduleConeFromCochainLinearEquiv f I m n h).apply_symm_apply (α, β)

theorem moduleHomDifferential_units_smul {m n : ℤ} {M N : LeftModule A}
    (r : ℤˣ) (z : aLinearCochains M N m) :
    moduleHomDifferential M N m n (r • z) = r • moduleHomDifferential M N m n z := by
  apply Subtype.ext
  exact δ_units_smul m n r z.val

end DGAlgebra

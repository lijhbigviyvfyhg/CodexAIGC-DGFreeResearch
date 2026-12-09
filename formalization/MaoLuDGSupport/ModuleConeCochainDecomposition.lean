import DGAlgebra.ModuleConeLift

/-! Homogeneous A-linear maps into a cone and their component decomposition. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M N P : LeftModule A}

theorem moduleConeLiftCochain_fst {m n : ℤ} (f : N ⟶ P)
    (α : aLinearCochains M N m) (β : aLinearCochains M P n) (h : n + 1 = m) :
    moduleCochainComp (moduleConeLiftCochain f α β h) (moduleConeFstCochain f) h = α := by
  apply Subtype.ext
  exact mappingCone.liftCochain_fst f.hom α.val β.val h

theorem moduleConeLiftCochain_snd {m n : ℤ} (f : N ⟶ P)
    (α : aLinearCochains M N m) (β : aLinearCochains M P n) (h : n + 1 = m) :
    moduleCochainComp (moduleConeLiftCochain f α β h) (moduleConeSndCochain f) (add_zero n) = β := by
  apply Subtype.ext
  exact mappingCone.liftCochain_snd f.hom α.val β.val h

theorem moduleConeLiftCochain_decomposition (f : N ⟶ P) (n : ℤ)
    (z : aLinearCochains M (moduleCone f) n) :
    moduleConeLiftCochain f
      (moduleCochainComp z (moduleConeFstCochain f) rfl)
      (moduleCochainComp z (moduleConeSndCochain f) (add_zero n)) rfl = z := by
  apply Subtype.ext
  apply (mappingCone.ext_cochain_to_iff f.hom n (n + 1) rfl).2
  constructor
  · exact mappingCone.liftCochain_fst f.hom _ _ rfl
  · exact mappingCone.liftCochain_snd f.hom _ _ rfl

def moduleConeCochainLinearEquiv (M : LeftModule A) (f : N ⟶ P) (n : ℤ) :
    aLinearCochains M (moduleCone f) n ≃ₗ[R]
      aLinearCochains M N (n + 1) × aLinearCochains M P n where
  toFun z := ⟨moduleCochainComp z (moduleConeFstCochain f) rfl,
    moduleCochainComp z (moduleConeSndCochain f) (add_zero n)⟩
  invFun z := moduleConeLiftCochain f z.1 z.2 rfl
  left_inv z := moduleConeLiftCochain_decomposition f n z
  right_inv z := Prod.ext (moduleConeLiftCochain_fst f z.1 z.2 rfl)
    (moduleConeLiftCochain_snd f z.1 z.2 rfl)
  map_add' z w := by
    apply Prod.ext <;> apply Subtype.ext
    · exact Cochain.add_comp z.val w.val (moduleConeFstCochain f).val rfl
    · exact Cochain.add_comp z.val w.val (moduleConeSndCochain f).val (add_zero n)
  map_smul' r z := by
    apply Prod.ext <;> apply Subtype.ext
    · exact Cochain.smul_comp r z.val (moduleConeFstCochain f).val rfl
    · exact Cochain.smul_comp r z.val (moduleConeSndCochain f).val (add_zero n)

end DGAlgebra

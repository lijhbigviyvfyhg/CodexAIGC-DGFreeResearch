import DGAlgebra.ModuleConeHomotopy

/-! A-linear maps out of a cone, with their prescribed graded components. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N P : LeftModule A}

def moduleConeFstCochain (f : M ⟶ N) : aLinearCochains (moduleCone f) M 1 :=
  ⟨(mappingCone.fst f.hom).val, by
    apply (isALinear_rightShift_iff _ 1 0 (zero_add 1)).1
    rw [← coneProjectionUnderlying_cochain]
    exact isALinear_strictMap (moduleConeProj f)⟩

def moduleConeDescCochain {m n : ℤ} (f : M ⟶ N) (α : aLinearCochains M P m)
    (β : aLinearCochains N P n) (h : m + 1 = n) : aLinearCochains (moduleCone f) P n :=
  moduleCochainComp (moduleConeFstCochain f) α (by omega) +
    moduleCochainComp (moduleConeSndCochain f) β (zero_add n)

theorem moduleConeDescCochain_val {m n : ℤ} (f : M ⟶ N) (α : aLinearCochains M P m)
    (β : aLinearCochains N P n) (h : m + 1 = n) :
    (moduleConeDescCochain f α β h).val =
      mappingCone.descCochain f.hom α.val β.val h := rfl

def moduleConeDesc (f : M ⟶ N) (α : aLinearCochains M P (-1)) (β : N ⟶ P)
    (h : δ (-1) 0 α.val = Cochain.ofHom (f ≫ β).hom) : moduleCone f ⟶ P := by
  letI : Mod_Class A.X (mappingCone f.hom) := (moduleCone f).mod
  letI : Mod_Class A.X P.X := P.mod
  let g : mappingCone f.hom ⟶ P.X := mappingCone.desc f.hom α.val β.hom
    (by simpa only [Mod_.comp_hom'] using h)
  have hmod : IsMod_Hom A.X g :=
    (isALinear_ofHom_iff (M := moduleCone f) (N := P) g).1 (by
      dsimp only [g]
      rw [mappingCone.ofHom_desc]
      exact (moduleConeDescCochain f α
        ⟨Cochain.ofHom β.hom, isALinear_strictMap β⟩ (neg_add_cancel 1)).property)
  exact Mod_.Hom.mk' g hmod.smul_hom

@[simp]
theorem moduleConeInr_desc (f : M ⟶ N) (α : aLinearCochains M P (-1)) (β : N ⟶ P)
    (h : δ (-1) 0 α.val = Cochain.ofHom (f ≫ β).hom) :
    moduleConeInr f ≫ moduleConeDesc f α β h = β := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext p
  exact mappingCone.inr_f_desc_f f.hom α.val β.hom
    (by simpa only [Mod_.comp_hom'] using h) p

theorem moduleConeInl_desc (f : M ⟶ N) (α : aLinearCochains M P (-1)) (β : N ⟶ P)
    (h : δ (-1) 0 α.val = Cochain.ofHom (f ≫ β).hom) :
    (moduleConeInlCochain f).val.comp (Cochain.ofHom (moduleConeDesc f α β h).hom)
      (add_zero (-1)) = α.val := by
  exact mappingCone.inl_desc f.hom α.val β.hom
    (by simpa only [Mod_.comp_hom'] using h)

theorem moduleCone_hom_ext {f : M ⟶ N} {g h : moduleCone f ⟶ P}
    (hinl : (moduleConeInlCochain f).val.comp (Cochain.ofHom g.hom) (add_zero (-1)) =
      (moduleConeInlCochain f).val.comp (Cochain.ofHom h.hom) (add_zero (-1)))
    (hinr : moduleConeInr f ≫ g = moduleConeInr f ≫ h) : g = h := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext p
  apply homotopyCofiber.ext_from_X f.hom (p + 1) p rfl
  · have hv := Cochain.congr_v hinl (p + 1) p (by omega)
    simpa only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v] using hv
  · exact congrArg (fun k : N ⟶ P => k.hom.f p) hinr

end DGAlgebra

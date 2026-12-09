import DGAlgebra.ModuleConeDesc

/-! A-linear maps into a cone, including the cocycle compatibility condition. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N P : LeftModule A}

def moduleConeLiftCochain {m n : ℤ} (f : M ⟶ N) (α : aLinearCochains P M m)
    (β : aLinearCochains P N n) (h : n + 1 = m) : aLinearCochains P (moduleCone f) n :=
  moduleCochainComp α (moduleConeInlCochain f) (by omega) +
    moduleCochainComp β ⟨Cochain.ofHom (moduleConeInr f).hom,
      isALinear_strictMap (moduleConeInr f)⟩ (add_zero n)

theorem moduleConeLiftCochain_val {m n : ℤ} (f : M ⟶ N) (α : aLinearCochains P M m)
    (β : aLinearCochains P N n) (h : n + 1 = m) :
    (moduleConeLiftCochain f α β h).val = mappingCone.liftCochain f.hom α.val β.val h := rfl

def moduleConeLift (f : M ⟶ N) (α : aLinearCochains P M 1)
    (hα : δ 1 2 α.val = 0) (β : aLinearCochains P N 0)
    (hβ : δ 0 1 β.val + α.val.comp (Cochain.ofHom f.hom) (add_zero 1) = 0) :
    P ⟶ moduleCone f := by
  letI : Mod_Class A.X P.X := P.mod
  letI : Mod_Class A.X (mappingCone f.hom) := (moduleCone f).mod
  let c : Cocycle P.X M.X 1 := Cocycle.mk α.val 2 rfl hα
  let g : P.X ⟶ mappingCone f.hom := mappingCone.lift f.hom c β.val hβ
  have hmod : IsMod_Hom A.X g :=
    (isALinear_ofHom_iff (M := P) (N := moduleCone f) g).1 (by
      dsimp only [g]
      rw [mappingCone.ofHom_lift]
      exact (moduleConeLiftCochain f α β (zero_add 1)).property)
  exact Mod_.Hom.mk' g hmod.smul_hom

theorem moduleConeLift_fst (f : M ⟶ N) (α : aLinearCochains P M 1)
    (hα : δ 1 2 α.val = 0) (β : aLinearCochains P N 0)
    (hβ : δ 0 1 β.val + α.val.comp (Cochain.ofHom f.hom) (add_zero 1) = 0) :
    (Cochain.ofHom (moduleConeLift f α hα β hβ).hom).comp (moduleConeFstCochain f).val
      (zero_add 1) = α.val := by
  exact mappingCone.lift_fst f.hom (Cocycle.mk α.val 2 rfl hα) β.val hβ

theorem moduleConeLift_snd (f : M ⟶ N) (α : aLinearCochains P M 1)
    (hα : δ 1 2 α.val = 0) (β : aLinearCochains P N 0)
    (hβ : δ 0 1 β.val + α.val.comp (Cochain.ofHom f.hom) (add_zero 1) = 0) :
    (Cochain.ofHom (moduleConeLift f α hα β hβ).hom).comp (moduleConeSndCochain f).val
      (zero_add 0) = β.val := by
  exact mappingCone.lift_snd f.hom (Cocycle.mk α.val 2 rfl hα) β.val hβ

theorem moduleCone_hom_ext_to {f : M ⟶ N} {g h : P ⟶ moduleCone f}
    (hfst : (Cochain.ofHom g.hom).comp (moduleConeFstCochain f).val (zero_add 1) =
      (Cochain.ofHom h.hom).comp (moduleConeFstCochain f).val (zero_add 1))
    (hsnd : (Cochain.ofHom g.hom).comp (moduleConeSndCochain f).val (zero_add 0) =
      (Cochain.ofHom h.hom).comp (moduleConeSndCochain f).val (zero_add 0)) : g = h := by
  apply Mod_.hom_ext
  apply Cochain.ofHom_injective
  exact (mappingCone.ext_cochain_to_iff f.hom 0 1 (zero_add 1)).2 ⟨hfst, hsnd⟩

def strictMapOfALinearCochain {M N : LeftModule A} (z : aLinearCochains M N 0)
    (hz : δ 0 1 z.val = 0) : M ⟶ N :=
  moduleCocycleToStrictMap ⟨z, by apply Subtype.ext; exact hz⟩

@[simp]
theorem strictMapOfALinearCochain_cochain {M N : LeftModule A} (z : aLinearCochains M N 0)
    (hz : δ 0 1 z.val = 0) : Cochain.ofHom (strictMapOfALinearCochain z hz).hom = z.val :=
  moduleCocycleToStrictMap_cochain M N _

end DGAlgebra

import MaoLuDual.Twist

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

@[simp] theorem twistModule_actionComponent (M : LeftModule A) (α : aLinearCochains M M 1)
    (hMC : δ 1 2 α.val+α.val.comp (n₁₂:=2) α.val (by omega)=0)
    (i j q : ℤ) (h : i+j=q) :
    actionComponent (twistModule M α hMC) i j q h=actionComponent M i j q h :=
  GradedAction.actionComponent_toModule _ i j q h

/-- Only the differential changes under twisting; graded linear Hom spaces agree. -/
def twistHomLinearEquiv (M : LeftModule A) (α : aLinearCochains M M 1)
    (hMC : δ 1 2 α.val+α.val.comp (n₁₂:=2) α.val (by omega)=0)
    (N : LeftModule A) (r : ℤ) :
    aLinearCochains (twistModule M α hMC) N r ≃ₗ[R] aLinearCochains M N r where
  toFun f := ⟨f.val,by
    apply (isALinear_iff_components _).2
    intro i j q h
    have he := (isALinear_iff_components f.val).1 f.property i j q h
    rw [twistModule_actionComponent] at he
    exact he⟩
  invFun f := ⟨f.val,by
    apply (isALinear_iff_components _).2
    intro i j q h
    rw [twistModule_actionComponent]
    exact (isALinear_iff_components f.val).1 f.property i j q h⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def twistMapOutChain (M : LeftModule A) (α : aLinearCochains M M 1)
    (hMC : δ 1 2 α.val+α.val.comp (n₁₂:=2) α.val (by omega)=0)
    {N : LeftModule A} (f : M ⟶ N)
    (hf : α.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0) :
    (twistModule M α hMC).X ⟶ N.X where
  f p := f.hom.f p
  comm' p q hpq := by
    change p+1=q at hpq
    symm
    change (twistComplex M α hMC).d p q ≫ f.hom.f q=f.hom.f p ≫ N.X.d p q
    rw [twistComplex_d M α hMC p q hpq,Preadditive.add_comp]
    have he := Cochain.congr_v hf p q hpq
    rw [Cochain.comp_v _ _ (add_zero 1) p q q hpq (by omega)] at he
    change α.val.v p q hpq ≫ f.hom.f q=0 at he
    rw [he,add_zero]
    exact (f.hom.comm p q).symm

/-- A strict map annihilating the perturbation extends to the twisted source. -/
def twistMapOut (M : LeftModule A) (α : aLinearCochains M M 1)
    (hMC : δ 1 2 α.val+α.val.comp (n₁₂:=2) α.val (by omega)=0)
    {N : LeftModule A} (f : M ⟶ N)
    (hf : α.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0) :
    twistModule M α hMC ⟶ N := by
  let g := twistMapOutChain M α hMC f hf
  have hg : IsMod_Hom A.X g :=
    (isModHom_iff_actionComponent (M:=twistModule M α hMC) (N:=N) g).2 (by
      intro i j q h
      rw [twistModule_actionComponent]
      exact (isModHom_iff_actionComponent f.hom).1 inferInstance i j q h)
  exact Mod_.Hom.mk' g hg.smul_hom

@[simp] theorem twistMapOut_f (M : LeftModule A) (α : aLinearCochains M M 1)
    (hMC : δ 1 2 α.val+α.val.comp (n₁₂:=2) α.val (by omega)=0)
    {N : LeftModule A} (f : M ⟶ N)
    (hf : α.val.comp (Cochain.ofHom f.hom) (add_zero 1)=0) (p : ℤ) :
    (twistMapOut M α hMC f hf).hom.f p=f.hom.f p := rfl

end
end MaoLuDual

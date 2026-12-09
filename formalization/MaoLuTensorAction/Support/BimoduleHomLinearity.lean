import MaoLuTensorAction.Support.BimoduleHomEvaluation

universe u
set_option maxHeartbeats 400000
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

theorem bimoduleHomModule_linear_iff_balanced (P : Bimod A B) (M : LeftModule A)
    (N : LeftModule B) (g : N.X ⟶ ((bimoduleHomModuleFunctor P).obj M).X) :
    IsMod_Hom B.X g ↔
      (P.actRight ▷ N.X) ≫ (moduleTensorUncurry (M := InternalBimodule.toLeftModule P) (N := M) g).hom =
        (α_ P.X B.X N.X).hom ≫ (P.X ◁ actionMap N) ≫
          (moduleTensorUncurry (M := InternalBimodule.toLeftModule P) (N := M) g).hom := by
  let L := InternalBimodule.toLeftModule P
  constructor
  · intro hg
    have he := hg.smul_hom
    change actionMap N ≫ g = (B.X ◁ g) ≫ actionMap ((bimoduleHomModuleFunctor P).obj M) at he
    have ht := congrArg
      (fun k : B.X ⊗ N.X ⟶ ((bimoduleHomModuleFunctor P).obj M).X =>
        moduleTensorUncurry (M := L) (N := M) k) he
    change moduleTensorUncurry (M := L) (N := M) (actionMap N ≫ g) =
      moduleTensorUncurry (M := L) (N := M) ((B.X ◁ g) ≫ actionMap ((bimoduleHomModuleFunctor P).obj M)) at ht
    rw [moduleTensorUncurry_precomp, bimoduleHomModule_uncurry_action_precomp] at ht
    have hu := congrArg Mod_.Hom.hom ht
    change (𝟙 P.X ⊗ₘ actionMap N) ≫ (moduleTensorUncurry (M := L) (N := M) g).hom =
      (α_ P.X B.X N.X).inv ≫ (P.actRight ⊗ₘ 𝟙 N.X) ≫
        (moduleTensorUncurry (M := L) (N := M) g).hom at hu
    rw [id_tensorHom, tensorHom_id] at hu
    apply (cancel_epi (α_ P.X B.X N.X).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hu.symm
  · intro hg
    constructor
    change actionMap N ≫ g = (B.X ◁ g) ≫ actionMap ((bimoduleHomModuleFunctor P).obj M)
    apply (moduleTensorHomEquiv L (B.X ⊗ N.X) M).symm.injective
    change moduleTensorUncurry (M := L) (N := M) (actionMap N ≫ g) =
      moduleTensorUncurry (M := L) (N := M) ((B.X ◁ g) ≫ actionMap ((bimoduleHomModuleFunctor P).obj M))
    rw [moduleTensorUncurry_precomp, bimoduleHomModule_uncurry_action_precomp]
    apply Mod_.hom_ext
    change (𝟙 P.X ⊗ₘ actionMap N) ≫ (moduleTensorUncurry (M := L) (N := M) g).hom =
      (α_ P.X B.X N.X).inv ≫ (P.actRight ⊗ₘ 𝟙 N.X) ≫
        (moduleTensorUncurry (M := L) (N := M) g).hom
    rw [id_tensorHom, tensorHom_id, hg, Iso.inv_hom_id_assoc]

theorem moduleTensorCurry_postcomp {M N N' : LeftModule A} {T : Complex.{u,u} R}
    (f : InternalModule.rightTensor M T ⟶ N) (g : N ⟶ N') :
    moduleTensorCurry (f ≫ g) = moduleTensorCurry f ≫ moduleHomPostcomp M g := by
  have h := (moduleTensorHomAdjunction M).homEquiv_naturality_right f g
  rw [moduleTensorHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv] at h
  exact h

end DGAlgebra

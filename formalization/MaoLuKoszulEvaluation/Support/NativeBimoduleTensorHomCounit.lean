import MaoLuKoszulEvaluation.Support.NativeBimoduleTensorHomComponents

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A C : Algebra R}

theorem nativeBimoduleTensorHomComposite_hom (P : Bimod B A) {M M' : Bimod B C} (f : M ⟶ M') :
    (Bimod.whiskerLeft P ((bimoduleHomDGFunctor P).bimoduleMap f)).hom =
      ((bimoduleTensorModuleFunctor P).map ((bimoduleHomModuleFunctor P).map (bimoduleLeftMap f))).hom := by
  rfl

theorem nativeBimoduleTensorHomCounitImage_hom (P : Bimod B A) (M : Bimod B C) :
    ((bimoduleHomDGFunctor P).bimoduleMap (nativeBimoduleTensorHomCounitApp P M)).hom =
      ((bimoduleHomModuleFunctor P).map
        ((bimoduleTensorHomAdjunction P).counit.app (InternalBimodule.toLeftModule M))).hom := by
  have h := congrArg
    (fun (g : InternalBimodule.toLeftModule (P.tensorBimod ((bimoduleHomDGFunctor P).bimoduleObj M)) ⟶
        InternalBimodule.toLeftModule M) => ((bimoduleHomModuleFunctor P).map g).hom)
    (nativeBimoduleTensorHomCounitApp_leftMap (C := C) P M)
  exact (congrArg Mod_.Hom.hom
    (nativeBimoduleHom_leftMap (C := C) P (nativeBimoduleTensorHomCounitApp P M))).trans h

def nativeBimoduleTensorHomCounit (P : Bimod B A) (C : Algebra R) :
    (bimoduleHomDGFunctor P).bimoduleFunctor C ⋙ InternalBimodule.tensorLeft P ⟶ 𝟭 (Bimod B C) where
  app := nativeBimoduleTensorHomCounitApp P
  naturality := by
    intro M M' f
    change Bimod.whiskerLeft P ((bimoduleHomDGFunctor P).bimoduleMap f) ≫
      nativeBimoduleTensorHomCounitApp P M' = nativeBimoduleTensorHomCounitApp P M ≫ f
    apply Bimod.hom_ext
    have hmapX := nativeBimoduleTensorHomComposite_hom (C := C) P f
    have hleft := congrArg
      (fun (k : (P.tensorBimod ((bimoduleHomDGFunctor P).bimoduleObj M)).X ⟶
          (P.tensorBimod ((bimoduleHomDGFunctor P).bimoduleObj M')).X) =>
        k ≫ (nativeBimoduleTensorHomCounitApp P M').hom) hmapX
    have hnatX := congrArg Mod_.Hom.hom ((bimoduleTensorHomAdjunction P).counit.naturality (bimoduleLeftMap f))
    exact hleft.trans hnatX

end DGAlgebra

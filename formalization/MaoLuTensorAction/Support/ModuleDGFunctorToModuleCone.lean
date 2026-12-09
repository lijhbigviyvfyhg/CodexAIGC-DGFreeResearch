import MaoLuTensorAction.Support.ModuleDGFunctorToModule

universe u
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctorToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGFunctorToModule A B)

def coneHom {M N : LeftModule A} (f : M ⟶ N) :
    moduleCone (F.toFunctor.map f) ⟶ F.toFunctor.obj (moduleCone f) :=
  moduleConeDesc (F.toFunctor.map f) (F.map (moduleConeInlCochain f))
    (F.toFunctor.map (moduleConeInr f)) (F.toUnderlying.coneInl_differential f)

theorem coneHom_hom {M N : LeftModule A} (f : M ⟶ N) :
    (F.coneHom f).hom = F.toUnderlying.coneHom f := rfl

def coneInv {M N : LeftModule A} (f : M ⟶ N) :
    F.toFunctor.obj (moduleCone f) ⟶ moduleCone (F.toFunctor.map f) :=
  moduleConeLift (F.toFunctor.map f) (F.map (moduleConeFstCochain f))
    (F.toUnderlying.coneFst_differential f) (F.map (moduleConeSndCochain f))
      (F.toUnderlying.coneSnd_differential f)

theorem coneInv_hom {M N : LeftModule A} (f : M ⟶ N) :
    (F.coneInv f).hom = F.toUnderlying.coneInv f := rfl

def coneIso {M N : LeftModule A} (f : M ⟶ N) :
    moduleCone (F.toFunctor.map f) ≅ F.toFunctor.obj (moduleCone f) where
  hom := F.coneHom f
  inv := F.coneInv f
  hom_inv_id := Mod_.hom_ext _ _ (F.toUnderlying.coneHom_inv_id f)
  inv_hom_id := Mod_.hom_ext _ _ (F.toUnderlying.coneInv_hom_id f)

end DGAlgebra.ModuleDGFunctorToModule

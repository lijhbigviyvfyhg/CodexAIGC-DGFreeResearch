import MaoLuTensorAction.Support.ModuleDGFunctorToModuleDerived
import MaoLuTensorAction.Support.CommShiftFaithfulRestriction

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

structure ModuleDGNatTrans (F G : ModuleDGFunctorToModule A B) where
  toNatTrans : F.toFunctor ⟶ G.toFunctor
  naturality {M N : LeftModule A} {n : ℤ} (f : aLinearCochains M N n) :
    moduleCochainComp (F.map f) (strictMapToModuleCocycle (toNatTrans.app N)).val (add_zero n) =
      moduleCochainComp (strictMapToModuleCocycle (toNatTrans.app M)).val (G.map f) (zero_add n)

namespace ModuleDGNatTrans
variable {F G : ModuleDGFunctorToModule A B} (τ : ModuleDGNatTrans F G)

theorem shiftHom_comm (M : LeftModule A) (n : ℤ) :
    F.shiftHom M n ≫ (τ.toNatTrans.app M)⟦n⟧' =
      τ.toNatTrans.app (shiftModule M n) ≫ G.shiftHom M n := by
  apply Mod_.hom_ext
  change (F.shiftHom M n).hom ≫ ((moduleShiftFunctor (A := B) n).map (τ.toNatTrans.app M)).hom =
    (τ.toNatTrans.app (shiftModule M n)).hom ≫ (G.shiftHom M n).hom
  rw [moduleShiftFunctor_map_hom, F.shiftHom_hom, G.shiftHom_hom]
  apply HomologicalComplex.Hom.ext
  funext p
  have h := congrArg Subtype.val (τ.naturality (moduleTranslationInv M n))
  change ((F.map (moduleTranslationInv M n)).val.comp
      (Cochain.ofHom (τ.toNatTrans.app M).hom) (add_zero n)) =
    (Cochain.ofHom (τ.toNatTrans.app (shiftModule M n)).hom).comp
      (G.map (moduleTranslationInv M n)).val (zero_add n) at h
  have hv := Cochain.congr_v h p (p + n) rfl
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.ofHom_v] at hv
  change (F.toUnderlying.shiftHom M n).f p ≫ (τ.toNatTrans.app M).hom.f (p + n) =
    (τ.toNatTrans.app (shiftModule M n)).hom.f p ≫ (G.toUnderlying.shiftHom M n).f p
  rw [ModuleDGFunctor.shiftHom_f, ModuleDGFunctor.shiftHom_f]
  exact hv

theorem commShift :
    letI := F.commShift
    letI := G.commShift
    NatTrans.CommShift τ.toNatTrans ℤ := by
  letI := F.commShift
  letI := G.commShift
  constructor
  intro n
  apply NatTrans.ext
  funext M
  exact τ.shiftHom_comm M n

def toHomotopy : F.toHomotopy ⟶ G.toHomotopy where
  app M := (toModuleHomotopy B).map (τ.toNatTrans.app M.as)
  naturality := by
    rintro ⟨M⟩ ⟨N⟩ f
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
    change (toModuleHomotopy B).map (F.toFunctor.map f) ≫
        (toModuleHomotopy B).map (τ.toNatTrans.app N) =
      (toModuleHomotopy B).map (τ.toNatTrans.app M) ≫ (toModuleHomotopy B).map (G.toFunctor.map f)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (toModuleHomotopy B).map (τ.toNatTrans.naturality f)

theorem toHomotopy_factors : Functor.whiskerLeft (toModuleHomotopy A) τ.toHomotopy =
    F.toHomotopyFactors.hom ≫ Functor.whiskerRight τ.toNatTrans (toModuleHomotopy B) ≫
      G.toHomotopyFactors.inv := by
  apply NatTrans.ext
  funext M
  change (toModuleHomotopy B).map (τ.toNatTrans.app M) =
    𝟙 _ ≫ (toModuleHomotopy B).map (τ.toNatTrans.app M) ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]

instance toHomotopy_commShift : NatTrans.CommShift τ.toHomotopy ℤ := by
  letI := F.commShift
  letI := G.commShift
  letI := τ.commShift
  letI := F.toHomotopyFactors_commShift
  letI := G.toHomotopyFactors_commShift
  haveI : NatTrans.CommShift (Functor.whiskerLeft (toModuleHomotopy A) τ.toHomotopy) ℤ := by
    rw [τ.toHomotopy_factors]
    infer_instance
  letI : ((Functor.whiskeringLeft (LeftModule A) (ModuleHomotopyCategory A)
      (ModuleHomotopyCategory B)).obj (toModuleHomotopy A)).Faithful := by
    change ((Functor.whiskeringLeft (LeftModule A) (CategoryTheory.Quotient (moduleHomotopyRelation A))
      (ModuleHomotopyCategory B)).obj (CategoryTheory.Quotient.functor (moduleHomotopyRelation A))).Faithful
    infer_instance
  exact commShift_of_faithful_precomposition (toModuleHomotopy A) τ.toHomotopy ℤ

def leftDerived : F.leftDerived ⟶ G.leftDerived :=
  Functor.whiskerLeft (projectiveDerivedSection A)
    (Functor.whiskerRight τ.toHomotopy (homotopyToDerived B))

def rightDerived : F.rightDerived ⟶ G.rightDerived :=
  Functor.whiskerLeft (injectiveDerivedSection A)
    (Functor.whiskerRight τ.toHomotopy (homotopyToDerived B))

instance leftDerived_commShift : NatTrans.CommShift τ.leftDerived ℤ :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft (projectiveDerivedSection A)
    (Functor.whiskerRight τ.toHomotopy (homotopyToDerived B))) ℤ)

instance rightDerived_commShift : NatTrans.CommShift τ.rightDerived ℤ :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft (injectiveDerivedSection A)
    (Functor.whiskerRight τ.toHomotopy (homotopyToDerived B))) ℤ)

end ModuleDGNatTrans
end DGAlgebra

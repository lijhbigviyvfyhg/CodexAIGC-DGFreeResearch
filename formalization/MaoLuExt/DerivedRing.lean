import MaoLuExt.KProjective
import MaoLuExt.ZeroComparison
import MaoLuExt.PolynomialEnd

namespace MaoLuExt
open MaoLuDG MaoLuResolution CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

/-- A base-linear functor acts on the actual endomorphism algebras. -/
def functorEndAlgHom {C E : Type*} [Category C] [Category E] [Preadditive C] [Preadditive E]
    [Linear R C] [Linear R E] (F : C ⥤ E) [F.Additive] [F.Linear R] (X : C) :
    CategoryTheory.End X →ₐ[R] CategoryTheory.End (F.obj X) where
  toFun := F.map
  map_one' := F.map_id X
  map_mul' f g := F.map_comp g f
  map_zero' := F.map_zero X X
  map_add' f g := F.map_add
  commutes' r := by change F.map (r • 𝟙 X)=r • 𝟙 (F.obj X); rw [CategoryTheory.Functor.map_smul,F.map_id X]

def strictHomotopyEndMap (S : FiniteSemiFree D n) :
    CategoryTheory.End (vectorModule S) →ₐ[R]
      CategoryTheory.End ((toModuleHomotopy (dgAlgebra D)).obj (vectorModule S)) :=
  functorEndAlgHom (toModuleHomotopy (dgAlgebra D)) (vectorModule S)

theorem strictHomotopyEndMap_bijective (S : FiniteSemiFree D n) :
    Function.Bijective (strictHomotopyEndMap S) := by
  constructor
  · intro f g h
    obtain ⟨s,hs⟩ := (toModuleHomotopy_map_eq_iff (dgAlgebra D) f g).mp h
    rw [end_negative_zero S (by decide : (-1 : ℤ)<0) s] at hs
    have he : Cochain.ofHom f.hom=Cochain.ofHom g.hom := by
      apply sub_eq_zero.mp
      simpa using hs.symm
    apply Mod_.hom_ext
    exact Cochain.ofHom_injective he
  · exact (toModuleHomotopy (dgAlgebra D)).map_surjective

def resolutionDerivedEndEquiv (S : FiniteSemiFree D n) :
    zeroEnd S ≃ₐ[R]
      CategoryTheory.End ((homotopyToDerived (dgAlgebra D)).obj
        ((toModuleHomotopy (dgAlgebra D)).obj (vectorModule S))) :=
  (zeroStrictEquiv S).trans
    ((AlgEquiv.ofBijective (strictHomotopyEndMap S) (strictHomotopyEndMap_bijective S)).trans
      (AlgEquiv.ofBijective
        (functorEndAlgHom (homotopyToDerived (dgAlgebra D))
          ((toModuleHomotopy (dgAlgebra D)).obj (vectorModule S)))
        (homotopyToDerived_map_bijective_of_KProjective (dgAlgebra D)
          ((isKProjective_iff _).mp (vectorModule_isKProjective S)))))

def conjugateEnd {C : Type*} [Category C] [Preadditive C] [Linear R C]
    {X Y : C} (e : X ≅ Y) : CategoryTheory.End X ≃ₐ[R] CategoryTheory.End Y where
  toFun f := e.inv ≫ f ≫ e.hom
  invFun g := e.hom ≫ g ≫ e.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by
    change e.inv ≫ ((f : X ⟶ X)+(g : X ⟶ X)) ≫ e.hom=
      (e.inv ≫ (f : X ⟶ X) ≫ e.hom)+(e.inv ≫ (g : X ⟶ X) ≫ e.hom)
    rw [← Category.assoc,Preadditive.comp_add,Preadditive.add_comp]
    simp only [Category.assoc]
  map_mul' f g := by simp [CategoryTheory.End.mul_def,Category.assoc]
  commutes' r := by change e.inv ≫ (r • 𝟙 X) ≫ e.hom=r • 𝟙 Y; simp

/-- Endomorphisms of the actual trivial DG module in the localized DG category. -/
abbrev ExtZero (D : DGData R) :=
  CategoryTheory.End ((homotopyToDerived (dgAlgebra D)).obj
    ((toModuleHomotopy (dgAlgebra D)).obj (trivialModule D)))

def augmentationDerivedIso (S : FiniteSemiFree D n) (i : Fin n)
    (hmin : ∀ v, augF i (S.delta v)=0) (hqi : IsQuasiIso (augmentationModule S i hmin)) :
    (homotopyToDerived (dgAlgebra D)).obj ((toModuleHomotopy (dgAlgebra D)).obj (vectorModule S)) ≅
      (homotopyToDerived (dgAlgebra D)).obj ((toModuleHomotopy (dgAlgebra D)).obj (trivialModule D)) := by
  let f := (toModuleHomotopy (dgAlgebra D)).map (augmentationModule S i hmin)
  have hf : homotopyQuasiIsomorphisms (dgAlgebra D) f :=
    (toModuleHomotopy_mem_quasiIso_iff (dgAlgebra D) _).mpr hqi
  haveI : IsIso ((homotopyToDerived (dgAlgebra D)).map f) :=
    Localization.inverts (homotopyToDerived (dgAlgebra D)) (homotopyQuasiIsomorphisms (dgAlgebra D)) f hf
  exact asIso ((homotopyToDerived (dgAlgebra D)).map f)

/-- Multiplication is Yoneda composition in the actual localized DG category. -/
def extPresentation1 (R : Type) [CommRing R] [Nontrivial R] :
    Truncated R 3 ≃ₐ[R] ExtZero (data1 R) :=
  ((zeroEndPresentation1 R).trans (resolutionDerivedEndEquiv (semiFree1 R))).trans
    (conjugateEnd (augmentationDerivedIso (semiFree1 R) 0 (augF_df1 0) (dgAugmentation1_quasiIso R)))

def extPresentation2 (R : Type) [CommRing R] [Nontrivial R] :
    Truncated R 4 ≃ₐ[R] ExtZero (data2 R) :=
  ((zeroEndPresentation2 R).trans (resolutionDerivedEndEquiv (semiFree2 R))).trans
    (conjugateEnd (augmentationDerivedIso (semiFree2 R) 0 (augF_df2 0) (dgAugmentation2_quasiIso R)))

end
end MaoLuExt

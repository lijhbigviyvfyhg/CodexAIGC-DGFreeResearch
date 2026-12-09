import DGAlgebra.ModuleConeQuasiIso
import DGAlgebra.ModuleFiber

universe u
open CategoryTheory HomologicalComplex Limits
open CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

theorem homotopyModuleCohomology_shiftMap_zero {X Y : ModuleHomotopyCategory A}
    (f : X ⟶ Y) (n q : ℤ) (hf : (homotopyModuleCohomology A (q + n)).map f = 0) :
    (homotopyModuleCohomology A q).map
      ((CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) n).map f) = 0 := by
  let e := homotopyModuleCohomologyShiftIso A n q
  apply (cancel_mono (e.app Y).hom).1
  rw [zero_comp]
  exact (e.hom.naturality f).trans (by rw [hf, comp_zero])

def homotopyFiberAugmentationSequence (g : M ⟶ M)
    (b : (toModuleHomotopy A).obj N ⟶ (toModuleHomotopy A).obj M)
    (hb : b ≫ (toModuleHomotopy A).map g = 0) : ShortComplex (ModuleHomotopyCategory A) :=
  ShortComplex.mk b ((toModuleHomotopy A).map g) hb

theorem homotopyFiberComparison_isIso (g : M ⟶ M)
    (b : (toModuleHomotopy A).obj N ⟶ (toModuleHomotopy A).obj M)
    (c : N ⟶ moduleFiber g)
    (hc : (toModuleHomotopy A).map c ≫ (toModuleHomotopy A).map (moduleFiberProjection g) = b)
    (hb : b ≫ (toModuleHomotopy A).map g = 0) (q : ℤ)
    [Epi ((homotopyModuleCohomology A (q + (-1))).map ((toModuleHomotopy A).map g))]
    [Mono ((homotopyModuleCohomology A q).map b)]
    (hexact : ((homotopyFiberAugmentationSequence g b hb).map (homotopyModuleCohomology A q)).Exact) :
    IsIso ((homotopyModuleCohomology A q).map ((toModuleHomotopy A).map c)) := by
  let H := homotopyModuleCohomology A q
  let Hm := homotopyModuleCohomology A (q + (-1))
  let T := homotopyFiberTriangle g
  have hT : T ∈ distTriang (ModuleHomotopyCategory A) := homotopyFiberTriangle_distinguished g
  haveI : Epi (Hm.map T.mor₂) := inferInstanceAs
    (Epi ((homotopyModuleCohomology A (q + (-1))).map ((toModuleHomotopy A).map g)))
  have hz : Hm.map T.mor₃ = 0 := by
    apply (cancel_epi (Hm.map T.mor₂)).1
    rw [← Functor.map_comp, comp_distTriang_mor_zero₂₃ T hT, Functor.map_zero, comp_zero]
  have hshift := homotopyModuleCohomology_shiftMap_zero T.mor₃ (-1) q hz
  change H.map ((CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (-1 : ℤ)).map T.mor₃) = 0 at hshift
  have hz' : H.map T.invRotate.mor₁ = 0 := by
    change H.map (- (CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (-1 : ℤ)).map T.mor₃ ≫ _) = 0
    simp only [Functor.map_neg, Functor.map_comp, hshift, neg_zero, zero_comp]
  let S₁ := (shortComplexOfDistTriangle T.invRotate (inv_rot_of_distTriang T hT)).map H
  have hS₁ : S₁.Exact := H.map_distinguished_exact T.invRotate (inv_rot_of_distTriang T hT)
  haveI : Mono (H.map ((toModuleHomotopy A).map (moduleFiberProjection g))) :=
    (S₁.exact_iff_mono (by exact hz')).1 hS₁
  let S₀ := (shortComplexOfDistTriangle T hT).map H
  have hS₀ : S₀.Exact := H.map_distinguished_exact T hT
  haveI : Mono S₀.f := inferInstanceAs (Mono (H.map ((toModuleHomotopy A).map (moduleFiberProjection g))))
  let hc₀ := hS₀.fIsKernel
  let S := (homotopyFiberAugmentationSequence g b hb).map H
  haveI : Mono S.f := inferInstanceAs (Mono (H.map b))
  let hc₁ := hexact.fIsKernel
  let e : H.obj ((toModuleHomotopy A).obj N) ≅ H.obj ((toModuleHomotopy A).obj (moduleFiber g)) :=
    hc₁.conePointUniqueUpToIso hc₀
  have he : e.hom ≫ H.map ((toModuleHomotopy A).map (moduleFiberProjection g)) = H.map b :=
    IsLimit.conePointUniqueUpToIso_hom_comp hc₁ hc₀ WalkingParallelPair.zero
  have hc' : H.map ((toModuleHomotopy A).map c) ≫
      H.map ((toModuleHomotopy A).map (moduleFiberProjection g)) = H.map b := by
    rw [← Functor.map_comp, hc]
  have hm : H.map ((toModuleHomotopy A).map c) = e.hom :=
    (cancel_mono (H.map ((toModuleHomotopy A).map (moduleFiberProjection g)))).1 (hc'.trans he.symm)
  change IsIso (H.map ((toModuleHomotopy A).map c))
  rw [hm]
  infer_instance

theorem moduleFiberMap_quasiIso_of_cohomology_exact (g : M ⟶ M)
    (b : (toModuleHomotopy A).obj N ⟶ (toModuleHomotopy A).obj M)
    (c : N ⟶ moduleFiber g)
    (hc : (toModuleHomotopy A).map c ≫ (toModuleHomotopy A).map (moduleFiberProjection g) = b)
    (hb : b ≫ (toModuleHomotopy A).map g = 0)
    (hepi : ∀ q : ℤ, Epi ((homotopyModuleCohomology A q).map ((toModuleHomotopy A).map g)))
    (hmono : ∀ q : ℤ, Mono ((homotopyModuleCohomology A q).map b))
    (hexact : ∀ q : ℤ,
      ((homotopyFiberAugmentationSequence g b hb).map (homotopyModuleCohomology A q)).Exact) :
    IsQuasiIso c := by
  apply module_quasiIso_of_homotopyCohomology_isIso
  intro q
  haveI := hepi (q + (-1))
  haveI := hmono q
  exact homotopyFiberComparison_isIso g b c hc hb q (hexact q)

end DGAlgebra

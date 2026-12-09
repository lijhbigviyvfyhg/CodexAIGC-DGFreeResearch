import DGAlgebra.ModuleCohomologyShift
import DGAlgebra.ModuleConeDesc

/-! A cohomological cokernel criterion for a map from a DG-module cone. -/

universe u
open CategoryTheory HomologicalComplex Limits
open CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

def homotopyConeAugmentationSequence (g : M ⟶ M) (b : M ⟶ N) (hb : g ≫ b = 0) :
    ShortComplex (ModuleHomotopyCategory A) :=
  ShortComplex.mk ((toModuleHomotopy A).map g) ((toModuleHomotopy A).map b) (by
    rw [← Functor.map_comp, hb, Functor.map_zero])

theorem homotopyConeComparison_isIso (g : M ⟶ M) (b : M ⟶ N)
    (c : moduleCone g ⟶ N) (hc : moduleConeInr g ≫ c = b) (hb : g ≫ b = 0) (q : ℤ)
    [Mono ((homotopyModuleCohomology A (q + 1)).map ((toModuleHomotopy A).map g))]
    [Epi ((homotopyModuleCohomology A q).map ((toModuleHomotopy A).map b))]
    (hexact : ((homotopyConeAugmentationSequence g b hb).map (homotopyModuleCohomology A q)).Exact) :
    IsIso ((homotopyModuleCohomology A q).map ((toModuleHomotopy A).map c)) := by
  let H := homotopyModuleCohomology A q
  let T := homotopyStandardTriangle g
  have hT : T ∈ distTriang (ModuleHomotopyCategory A) := moduleStandardTriangle_distinguished g
  haveI : Mono (H.map ((CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map T.mor₁)) :=
    homotopyModuleCohomology_shiftMap_mono A ((toModuleHomotopy A).map g) 1 q
  have hz : H.map T.mor₃ = 0 := by
    apply (cancel_mono (H.map ((CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map T.mor₁))).1
    rw [← Functor.map_comp, comp_distTriang_mor_zero₃₁ T hT, Functor.map_zero, zero_comp]
  let S₁ := (shortComplexOfDistTriangle T.rotate (rot_of_distTriang T hT)).map H
  have hS₁ : S₁.Exact := H.map_distinguished_exact T.rotate (rot_of_distTriang T hT)
  haveI : Epi (H.map ((toModuleHomotopy A).map (moduleConeInr g))) :=
    (S₁.exact_iff_epi (by exact hz)).1 hS₁
  let S₀ := (shortComplexOfDistTriangle T hT).map H
  have hS₀ : S₀.Exact := H.map_distinguished_exact T hT
  haveI : Epi S₀.g := inferInstanceAs (Epi (H.map ((toModuleHomotopy A).map (moduleConeInr g))))
  let hc₀ := hS₀.gIsCokernel
  let S := (homotopyConeAugmentationSequence g b hb).map H
  haveI : Epi S.g := inferInstanceAs (Epi ((homotopyModuleCohomology A q).map ((toModuleHomotopy A).map b)))
  let hc₁ := hexact.gIsCokernel
  let e : H.obj ((toModuleHomotopy A).obj (moduleCone g)) ≅ H.obj ((toModuleHomotopy A).obj N) :=
    hc₀.coconePointUniqueUpToIso hc₁
  have he : H.map ((toModuleHomotopy A).map (moduleConeInr g)) ≫ e.hom =
      H.map ((toModuleHomotopy A).map b) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hc₀ hc₁ WalkingParallelPair.one
  have hc' : H.map ((toModuleHomotopy A).map (moduleConeInr g)) ≫
      H.map ((toModuleHomotopy A).map c) = H.map ((toModuleHomotopy A).map b) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hc]
  have hm : H.map ((toModuleHomotopy A).map c) = e.hom :=
    (cancel_epi (H.map ((toModuleHomotopy A).map (moduleConeInr g)))).1 (hc'.trans he.symm)
  change IsIso (H.map ((toModuleHomotopy A).map c))
  rw [hm]
  infer_instance

theorem module_quasiIso_of_homotopyCohomology_isIso (f : M ⟶ N)
    (h : ∀ q : ℤ, IsIso ((homotopyModuleCohomology A q).map ((toModuleHomotopy A).map f))) :
    IsQuasiIso f := by
  change QuasiIso f.hom
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI := h q
  let eM := (homotopyModuleCohomologyFactors A q).app M
  let eN := (homotopyModuleCohomologyFactors A q).app N
  have hnat : (homotopyModuleCohomology A q).map ((toModuleHomotopy A).map f) ≫ eN.hom =
      eM.hom ≫ homologyMap f.hom q :=
    (homotopyModuleCohomologyFactors A q).hom.naturality f
  have hm : homologyMap f.hom q =
      eM.inv ≫ (homotopyModuleCohomology A q).map ((toModuleHomotopy A).map f) ≫ eN.hom := by
    apply (cancel_epi eM.hom).1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hnat.symm
  rw [hm]
  infer_instance

theorem moduleConeMap_quasiIso_of_cohomology_exact (g : M ⟶ M) (b : M ⟶ N)
    (c : moduleCone g ⟶ N) (hc : moduleConeInr g ≫ c = b) (hb : g ≫ b = 0)
    (hmono : ∀ q : ℤ, Mono ((homotopyModuleCohomology A q).map ((toModuleHomotopy A).map g)))
    (hepi : ∀ q : ℤ, Epi ((homotopyModuleCohomology A q).map ((toModuleHomotopy A).map b)))
    (hexact : ∀ q : ℤ,
      ((homotopyConeAugmentationSequence g b hb).map (homotopyModuleCohomology A q)).Exact) :
    IsQuasiIso c := by
  apply module_quasiIso_of_homotopyCohomology_isIso
  intro q
  haveI := hmono (q + 1)
  haveI := hepi q
  exact homotopyConeComparison_isIso g b c hc hb q (hexact q)

end DGAlgebra

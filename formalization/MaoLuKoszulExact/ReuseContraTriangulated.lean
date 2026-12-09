import MaoLuKoszulExact.ReuseContraTriangle

open DGAlgebra

/-! Every genuine contravariant DG module-valued functor descends to a triangulated functor. -/

universe u
set_option maxHeartbeats 500000
open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

def homotopyStandardIso {M N : LeftModule A} (f : M ⟶ N) :
    (F.toHomotopy.mapTriangle.obj ((triangleOpEquivalence (ModuleHomotopyCategory A)).functor.obj
      (Opposite.op (homotopyStandardTriangle f)))).rotate ≅
        homotopyStandardTriangle (F.toFunctor.map f.op) := by
  letI := F.triangulatedCommShift
  letI := F.toHomotopyFactors_commShift
  let T := (triangleOpEquivalence (LeftModule A)).functor.obj (Opposite.op (moduleStandardTriangle f))
  let Q := toModuleHomotopy B
  let e : F.toHomotopy.mapTriangle.obj
      ((triangleOpEquivalence (ModuleHomotopyCategory A)).functor.obj
        (Opposite.op (homotopyStandardTriangle f))) ≅
      Q.mapTriangle.obj (F.toFunctor.mapTriangle.obj T) :=
    F.toHomotopy.mapTriangle.mapIso ((toModuleHomotopy A).mapTriangleOpCompTriangleOpEquivalenceFunctorApp
      (moduleStandardTriangle f)) ≪≫
      ((Functor.mapTriangleCompIso (toModuleHomotopy A).op F.toHomotopy).symm.app T) ≪≫
      ((Functor.mapTriangleIso F.toHomotopyFactors).app T) ≪≫
      ((Functor.mapTriangleCompIso F.toFunctor Q).app T)
  exact (rotate _).mapIso e ≪≫
    (Q.mapTriangleRotateIso.app (F.toFunctor.mapTriangle.obj T)) ≪≫
      Q.mapTriangle.mapIso (F.standardTriangleIso f).symm

theorem toHomotopy_standard_distinguished {M N : LeftModule A} (f : M ⟶ N) :
    F.toHomotopy.mapTriangle.obj ((triangleOpEquivalence (ModuleHomotopyCategory A)).functor.obj
      (Opposite.op (homotopyStandardTriangle f))) ∈ distTriang (ModuleHomotopyCategory B) := by
  apply (Pretriangulated.rotate_distinguished_triangle _).2
  exact isomorphic_distinguished _ (moduleStandardTriangle_distinguished (F.toFunctor.map f.op)) _
    (F.homotopyStandardIso f)

instance toHomotopy_isTriangulated : F.toHomotopy.IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨T', hT', ⟨e⟩⟩ := (mem_distTriang_op_iff' T).1 hT
    change moduleDistinguishedTriangles A T' at hT'
    obtain ⟨M, N, f, ⟨e'⟩⟩ := hT'
    exact isomorphic_distinguished _ (F.toHomotopy_standard_distinguished f) _
      (F.toHomotopy.mapTriangle.mapIso
        (e ≪≫ (triangleOpEquivalence (ModuleHomotopyCategory A)).functor.mapIso e'.symm.op))

end MaoLuKoszulExact.ModuleDGContravariantToModule

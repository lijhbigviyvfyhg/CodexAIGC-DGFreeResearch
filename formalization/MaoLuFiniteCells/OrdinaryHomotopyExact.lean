import MaoLuFiniteCells.OrdinaryConeTriangle

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Pretriangulated HomologicalComplex DGAlgebra
open MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance ordinaryHomotopyExactDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem ordinaryDerived_cone_distinguished {K L : CochainComplex (ModuleCat.{0} S) ℤ} (f : K⟶L) :
    (DerivedCategory.Q (C := ModuleCat S)).mapTriangle.obj (CochainComplex.mappingCone.triangle f)∈
      distTriang (DerivedCategory (ModuleCat S)) :=
  (DerivedCategory.mem_distTriang_iff _).2 ⟨K,L,f,⟨Iso.refl _⟩⟩

def homotopyOrdinaryStandardIso {M N : LeftModule (constantAlgebra (R := R) S)} (f : M⟶N) :
    (homotopyOrdinaryInput (R := R) (S := S)).mapTriangle.obj (homotopyStandardTriangle f)≅
      (DerivedCategory.Q (C := ModuleCat S)).mapTriangle.obj (CochainComplex.mappingCone.triangle (ordinaryMap f)) :=
  ((Functor.mapTriangleCompIso (toModuleHomotopy _) homotopyOrdinaryInput).symm.app (moduleStandardTriangle f))≪≫
    ((Functor.mapTriangleIso homotopyOrdinaryInputFactors).app (moduleStandardTriangle f))≪≫
    ((Functor.mapTriangleCompIso signedOrdinary (DerivedCategory.Q (C := ModuleCat S))).app (moduleStandardTriangle f))≪≫
    (DerivedCategory.Q (C := ModuleCat S)).mapTriangle.mapIso (signedOrdinaryTriangleIso f)

instance homotopyOrdinaryInput_exact : (homotopyOrdinaryInput (R := R) (S := S)).IsTriangulated where
  map_distinguished T hT := by
    change moduleDistinguishedTriangles (constantAlgebra S) T at hT
    obtain ⟨M,N,f,⟨e⟩⟩ := hT
    exact isomorphic_distinguished _ (ordinaryDerived_cone_distinguished (ordinaryMap f)) _
      (homotopyOrdinaryInput.mapTriangle.mapIso e≪≫homotopyOrdinaryStandardIso f)

end
end MaoLuFiniteCells

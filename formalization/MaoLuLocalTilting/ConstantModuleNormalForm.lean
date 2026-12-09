import MaoLuLocalTilting.MinimalNormalForm

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module DGAlgebra
open MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Nontrivial S]

/-- Transport the proved strict complex normal form through the actual constant-DG
module equivalence. No assertion about the right action of a bimodule is made. -/
def minimalConstantModuleStalkIso (M : LeftModule (constantAlgebra (R := R) S))
    (rank : ℤ → ℕ) (b : ∀ i : ℤ, Basis (Fin (rank i)) S ((ordinaryComplex M).X i))
    (I : Ideal S) (hmin : IsMinimalOverIdeal (ordinaryComplex M) rank b I)
    (p q : ℤ) (hpq : p≤q) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero ((ordinaryComplex M).X i))
    (hhi : ∀ i : ℤ, q < i → IsZero ((ordinaryComplex M).X i))
    (c : S) (hne : c≠0) (hc : ∀ a ∈ I, c*a=0)
    (hneg : HasNoNegativeSelfHom (ordinaryComplex M))
    (hcomm : HasCommutativeHomotopyEnd (ordinaryComplex M)) :
    M ≅ (constantModuleEquivalence (R := R) (S := S)).inverse.obj
      ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S)) :=
  (constantModuleEquivalence (R := R) (S := S)).unitIso.app M ≪≫
    (constantModuleEquivalence (R := R) (S := S)).inverse.mapIso
      (minimalStalkIso (ordinaryComplex M) rank b I hmin p q hpq ip iq hlo hhi c hne hc hneg hcomm)

def minimalConstantModuleDerivedStalkIso (M : LeftModule (constantAlgebra (R := R) S))
    (rank : ℤ → ℕ) (b : ∀ i : ℤ, Basis (Fin (rank i)) S ((ordinaryComplex M).X i))
    (I : Ideal S) (hmin : IsMinimalOverIdeal (ordinaryComplex M) rank b I)
    (p q : ℤ) (hpq : p≤q) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero ((ordinaryComplex M).X i))
    (hhi : ∀ i : ℤ, q < i → IsZero ((ordinaryComplex M).X i))
    (c : S) (hne : c≠0) (hc : ∀ a ∈ I, c*a=0)
    (hneg : HasNoNegativeSelfHom (ordinaryComplex M))
    (hcomm : HasCommutativeHomotopyEnd (ordinaryComplex M)) :
    (toDerived (constantAlgebra (R := R) S)).obj M ≅
      (toDerived _).obj ((constantModuleEquivalence (R := R) (S := S)).inverse.obj
        ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S))) :=
  (toDerived _).mapIso
    (minimalConstantModuleStalkIso M rank b I hmin p q hpq ip iq hlo hhi c hne hc hneg hcomm)

end
end MaoLuLocalTilting

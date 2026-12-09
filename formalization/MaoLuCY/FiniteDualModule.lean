import MaoLuCY.PairDualComplex
import MaoLuCY.TripleDualComplex
import MaoLuCY.FiniteDualAction

namespace MaoLuCY
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 300000

/-- Upgrade the full complex duality to an actual right DG module isomorphism. -/
def finiteDualModuleIso (A : DGAlgebra.Algebra R) {n : ℕ}
    (S : FiniteCellData (enveloping A A) n)
    (e : S.source.X ≅ (homRightModule (Bimod.regular (enveloping A A)) S.source).X)
    (he : ∀ q, e.hom.f q=ModuleCat.ofHom (finiteDualLinearEquiv A S q).toLinearMap) :
    (envelopingRightFunctor A).obj S.source ≅ homRightModule (Bimod.regular (enveloping A A)) S.source :=
  Bimod.isoOfIso e
    (by
      rw [unitLeftAction,unitLeftAction]
      exact (leftUnitor_naturality e.hom).symm)
    (by
      apply tensor_hom_ext
      intro p i q h v b
      change e.hom.f q
          (rightElem ((envelopingRightFunctor A).obj S.source) p i q h v b)=
        (homRightModule (Bimod.regular (enveloping A A)) S.source).actRight.f q
          ((e.hom ▷ (enveloping A A).X).f q
            (tmul ((envelopingRightFunctor A).obj S.source).X (enveloping A A).X p i q h v b))
      have hw := tmul_whiskerRight e.hom (enveloping A A).X p i q h v b
      calc
        _ = rightElem (homRightModule (Bimod.regular (enveloping A A)) S.source)
            p i q h (e.hom.f p v) b := by
          rw [he,he]
          exact finiteDualLinear_right A S p i q h v b
        _ = _ := (congrArg
          (fun w => (homRightModule (Bimod.regular (enveloping A A)) S.source).actRight.f q w) hw).symm)

def pairDualModuleIso (A : DGAlgebra.Algebra R) (c : MaurerPair A) :
    (envelopingRightFunctor A).obj (pairCellData (envelopingMaurerPair c)).source ≅
      homRightModule (Bimod.regular (enveloping A A)) (pairCellData (envelopingMaurerPair c)).source :=
  finiteDualModuleIso A _ (pairDualComplexIso A c) (fun _ => rfl)

def tripleDualModuleIso (A : DGAlgebra.Algebra R) (c : MaurerTriple A) :
    (envelopingRightFunctor A).obj (tripleCellData (envelopingMaurerTriple c)).source ≅
      homRightModule (Bimod.regular (enveloping A A)) (tripleCellData (envelopingMaurerTriple c)).source :=
  finiteDualModuleIso A _ (tripleDualComplexIso A c) (fun _ => rfl)

end
end MaoLuCY

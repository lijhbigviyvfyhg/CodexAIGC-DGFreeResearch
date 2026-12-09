import MaoLuKoszulPerfect.DGTransformation
import MaoLuKoszulPerfect.CommShiftReflection
import MaoLuTensorSupport.ModuleDGFunctorTriangulated

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

namespace DGTransformation
variable {F G : ModuleDGFunctor A} (T : DGTransformation F G)

def toHomotopy : F.toHomotopy ⟶ G.toHomotopy where
  app N := (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (T.toNatTrans.app N.as)
  naturality N N' f := by
    obtain ⟨f,rfl⟩ := (toModuleHomotopy A).map_surjective
      (f : (toModuleHomotopy A).obj N.as ⟶ (toModuleHomotopy A).obj N'.as)
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (F.toFunctor.map f) ≫
        (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (T.toNatTrans.app N'.as) =
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (T.toNatTrans.app N.as) ≫
        (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (G.toFunctor.map f)
    rw [← Functor.map_comp,← Functor.map_comp,T.toNatTrans.naturality]

theorem toHomotopy_factor :
    Functor.whiskerLeft (toModuleHomotopy A) T.toHomotopy =
      F.toHomotopyFactors.hom ≫
        Functor.whiskerRight T.toNatTrans (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)) ≫
          G.toHomotopyFactors.inv := by
  apply NatTrans.ext
  funext N
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]
  rfl

instance toHomotopy_commShift : NatTrans.CommShift T.toHomotopy ℤ := by
  letI := F.signedCommShift
  letI := G.signedCommShift
  letI := F.toHomotopyFactors_commShift
  letI := G.toHomotopyFactors_commShift
  letI := T.signedCommShift
  letI : ((Functor.whiskeringLeft (LeftModule A) (ModuleHomotopyCategory A)
      (HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ))).obj (toModuleHomotopy A)).Faithful :=
    inferInstanceAs ((Functor.whiskeringLeft (LeftModule A)
      (CategoryTheory.Quotient (moduleHomotopyRelation A))
      (HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ))).obj
        (CategoryTheory.Quotient.functor (moduleHomotopyRelation A))).Faithful
  letI : NatTrans.CommShift (Functor.whiskerLeft (toModuleHomotopy A) T.toHomotopy) ℤ := by
    rw [T.toHomotopy_factor]
    infer_instance
  exact commShift_of_faithful_precomp (toModuleHomotopy A) T.toHomotopy

end DGTransformation
end
end MaoLuKoszulPerfect

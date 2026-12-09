import MaoLuFieldModels.Formality
import Mathlib.CategoryTheory.GradedObject

namespace MaoLuFieldModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {k : Type} [Field k]
local instance gradedFieldDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} k) :=
  HasDerivedCategory.standard _

def zeroComplexFunctor : GradedObject ℤ (ModuleCat.{0} k)⥤CochainComplex (ModuleCat.{0} k) ℤ where
  obj := zeroComplex
  map f := { f := f, comm' := fun _ _ _ => by simp only [zeroComplex,zero_comp,comp_zero] }

instance zeroComplexFunctor_full : (zeroComplexFunctor (k := k)).Full where
  map_surjective {V W} f := ⟨fun i => f.f i,by apply HomologicalComplex.hom_ext; intro i; rfl⟩

instance zeroComplexFunctor_faithful : (zeroComplexFunctor (k := k)).Faithful where
  map_injective {V W f g} hfg := by
    funext i
    exact congrArg (fun z : zeroComplex V⟶zeroComplex W => z.f i) hfg

def gradedToHomotopy : GradedObject ℤ (ModuleCat.{0} k)⥤HomotopyCategory (ModuleCat.{0} k) (ComplexShape.up ℤ) :=
  zeroComplexFunctor⋙HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)

instance gradedToHomotopy_full : (gradedToHomotopy (k := k)).Full :=
  inferInstanceAs ((zeroComplexFunctor (k := k)⋙HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)).Full)

instance gradedToHomotopy_faithful : (gradedToHomotopy (k := k)).Faithful where
  map_injective {V W f g} hfg := by
    apply (zeroComplexFunctor (k := k)).map_injective
    exact zeroComplex_homotopic_eq _ _ (HomotopyCategory.homotopyOfEq _ _ hfg)

instance gradedToHomotopy_essSurj : (gradedToHomotopy (k := k)).EssSurj where
  mem_essImage X := by
    obtain ⟨K,rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    exact ⟨(fun i => K.homology i),⟨HomotopyCategory.isoOfHomotopyEquiv (homologyModelHomotopyEquiv K)⟩⟩

def gradedHomotopyEquivalence :
    GradedObject ℤ (ModuleCat.{0} k)≌HomotopyCategory (ModuleCat.{0} k) (ComplexShape.up ℤ) := by
  letI : (gradedToHomotopy (k := k)).IsEquivalence := ⟨inferInstance,inferInstance,inferInstance⟩
  exact (gradedToHomotopy (k := k)).asEquivalence

def gradedDerivedEquivalence : GradedObject ℤ (ModuleCat.{0} k)≌DerivedCategory (ModuleCat.{0} k) :=
  gradedHomotopyEquivalence.trans fieldHomotopyDerivedEquivalence

def gradedDerivedHomologyIso (K : CochainComplex (ModuleCat.{0} k) ℤ) :
    (gradedDerivedEquivalence (k := k)).functor.obj (fun i => K.homology i)≅
      (DerivedCategory.Q (C := ModuleCat k)).obj K :=
  (DerivedCategory.quotientCompQhIso (ModuleCat k)).app (homologyComplex K)≪≫homologyDerivedIso K

end
end MaoLuFieldModels

import MaoLuDerivedTensor.RestrictionCochain
import MaoLuDerivedTensor.DGKernel

namespace MaoLuDerivedTensor
open CategoryTheory DGAlgebra Limits
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def restrictionDGFunctor (f : A ⟶ B) (F : ModuleDGFunctor A) : ModuleDGFunctor B where
  toFunctor := restrictScalars f ⋙ F.toFunctor
  mapCochain N N' n := (F.mapCochain _ _ n).comp (restrictionCochainLinearMap f N N' n)
  map_ofHom g := by
    change F.map (restrictionCochain f (strictMapToModuleCocycle g).val) = _
    rw [restrictionCochain_ofHom]
    exact F.map_ofHom ((restrictScalars f).map g)
  map_comp g h hnt := by
    change F.map (restrictionCochain f (moduleCochainComp g h hnt)) = _
    rw [restrictionCochain_comp]
    exact F.map_comp (restrictionCochain f g) (restrictionCochain f h) hnt
  map_differential g := by
    change δ _ _ (F.map (restrictionCochain f g)) = F.map (restrictionCochain f (moduleHomDifferential _ _ _ _ g))
    rw [restrictionCochain_differential]
    exact F.map_differential (restrictionCochain f g)

instance restrictionDGFunctor_preservesCoproducts (f : A ⟶ B) (F : ModuleDGFunctor A)
    (S : Type u) [PreservesColimitsOfShape (Discrete S) F.toFunctor] :
    PreservesColimitsOfShape (Discrete S) (restrictionDGFunctor f F).toFunctor :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete S) (restrictScalars f ⋙ F.toFunctor))

def restrictedTensorDGFunctor (f : A ⟶ B) (M : RightModule A) : ModuleDGFunctor B where
  toFunctor := restrictScalars f ⋙ relativeTensorCovariant M
  mapCochain N N' n := (relativeTensorLeftCochainLinearMap M _ _ n).comp
    (restrictionCochainLinearMap f N N' n)
  map_ofHom g := by
    change relativeTensorLeftCochain M (restrictionCochain f (strictMapToModuleCocycle g).val) = _
    rw [restrictionCochain_ofHom,relativeTensorLeftCochain_ofHom]
    rfl
  map_comp g h hnt := by
    change relativeTensorLeftCochain M (restrictionCochain f (moduleCochainComp g h hnt)) = _
    rw [restrictionCochain_comp,relativeTensorLeftCochain_comp]
    rfl
  map_differential g := by
    change δ _ _ (relativeTensorLeftCochain M (restrictionCochain f g)) = _
    rw [relativeTensorLeftCochain_differential,← restrictionCochain_differential]
    rfl

instance restrictedTensor_preservesCoproducts (f : A ⟶ B) (M : RightModule A) (S : Type u) :
    PreservesColimitsOfShape (Discrete S) (restrictedTensorDGFunctor f M).toFunctor :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete S) (restrictScalars f ⋙ relativeTensorCovariant M))

theorem isKFlat_restriction_of_regular (f : A ⟶ B)
    (hregular : IsKFlat ((restrictScalars f).obj (regularModule B)))
    (P : LeftModule B) (hP : IsKProjective P) : IsKFlat ((restrictScalars f).obj P) := by
  intro M hM
  exact dgFunctor_acyclic_of_projective (restrictedTensorDGFunctor f M) (hregular M hM) P hP

end
end MaoLuDerivedTensor

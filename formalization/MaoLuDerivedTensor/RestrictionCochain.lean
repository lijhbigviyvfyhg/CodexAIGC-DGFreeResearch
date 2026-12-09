import MaoLuTensorSupport

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem restriction_actionComponent (f : A ⟶ B) (M : LeftModule B)
    (i p q : ℤ) (h : i+p=q) :
    actionComponent ((restrictScalars f).obj M) i p q h =
      (f.hom.f i ▷ M.X.X p) ≫ actionComponent M i p q h := by
  change ιTensorObj A.X M.X i p q h ≫ ((f.hom ▷ M.X) ≫ actionMap M).f q = _
  rw [HomologicalComplex.comp_f,← Category.assoc,ιTensorObj_whiskerRight_f]
  rfl

theorem restriction_actionCochain (f : A ⟶ B) (M : LeftModule B) (i : ℤ) (a : A.X.X i) :
    actionCochain ((restrictScalars f).obj M) i a = actionCochain M i (f.hom.f i a) := by
  apply Cochain.ext
  intro p q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (actionComponent ((restrictScalars f).obj M) i p q (by omega)).hom
      (a ⊗ₜ[R] x) = (actionComponent M i p q (by omega)).hom (f.hom.f i a ⊗ₜ[R] x)
  rw [restriction_actionComponent]
  rfl

def restrictionCochain (f : A ⟶ B) {M N : LeftModule B} {n : ℤ}
    (g : aLinearCochains M N n) :
    aLinearCochains ((restrictScalars f).obj M) ((restrictScalars f).obj N) n :=
  ⟨g.val,by
    intro i t h a
    rw [restriction_actionCochain,restriction_actionCochain]
    exact g.property i t h (f.hom.f i a)⟩

def restrictionCochainLinearMap (f : A ⟶ B) (M N : LeftModule B) (n : ℤ) :
    aLinearCochains M N n →ₗ[R]
      aLinearCochains ((restrictScalars f).obj M) ((restrictScalars f).obj N) n where
  toFun := restrictionCochain f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictionCochain_ofHom (f : A ⟶ B) {M N : LeftModule B} (g : M ⟶ N) :
    restrictionCochain f (strictMapToModuleCocycle g).val =
      (strictMapToModuleCocycle ((restrictScalars f).map g)).val := rfl

theorem restrictionCochain_comp (f : A ⟶ B) {M N P : LeftModule B} {n m t : ℤ}
    (g : aLinearCochains M N n) (h : aLinearCochains N P m) (hnt : n+m=t) :
    restrictionCochain f (moduleCochainComp g h hnt)=
      moduleCochainComp (restrictionCochain f g) (restrictionCochain f h) hnt := rfl

theorem restrictionCochain_differential (f : A ⟶ B) {M N : LeftModule B} {n m : ℤ}
    (g : aLinearCochains M N n) :
    restrictionCochain f (moduleHomDifferential M N n m g)=
      moduleHomDifferential _ _ n m (restrictionCochain f g) := rfl

instance forgetDGModuleReflectsIsomorphisms (A : DGAlgebra.Algebra R) :
    (forgetModule A).ReflectsIsomorphisms where
  reflects {M N} f := by
    intro hf
    letI : IsIso f.hom := hf
    letI : IsMod_Hom A.X (asIso f.hom).hom := Mod_.Hom.isMod_Hom f
    let e : M ≅ N := InternalModule.isoOfUnderlyingIso (asIso f.hom)
    have he : e.hom=f := Mod_.hom_ext _ _ rfl
    rw [← he]
    infer_instance

instance restriction_preservesCoproducts (f : A ⟶ B) (S : Type u) :
    PreservesColimitsOfShape (Discrete S) (restrictScalars f) := by
  letI : ReflectsColimitsOfShape (Discrete S) (forgetModule A) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  letI : PreservesColimitsOfShape (Discrete S) (restrictScalars f ⋙ forgetModule A) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete S) (forgetModule B))
  exact preservesColimitsOfShape_of_reflects_of_preserves (restrictScalars f) (forgetModule A)

end
end MaoLuDerivedTensor

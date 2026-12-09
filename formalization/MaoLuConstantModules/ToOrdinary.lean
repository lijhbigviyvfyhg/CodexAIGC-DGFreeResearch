import MaoLuConstantModules.Scalars

namespace MaoLuConstantModules
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem morphism_smul {M N : LeftModule (constantAlgebra (R := R) S)} (f : M ⟶ N)
    (q : ℤ) (s : S) (m : M.X.X q) : f.hom.f q (scalarLinear M q s m)=scalarLinear N q s (f.hom.f q m) := by
  let τ := leftElementAction (constantAlgebra S) (baseAlgebra R) (constantElement (R := R) s)
  let BM := InternalModule.toBimodObj (constantAlgebra S) M
  let BN := InternalModule.toBimodObj (constantAlgebra S) N
  have h := congrArg (fun z => z.f q m)
    (τ.naturality ((InternalModule.toBimod (constantAlgebra S)).map f))
  change (τ.app BN).f q (f.hom.f q m)=f.hom.f q ((τ.app BM).f q m) at h
  calc
    f.hom.f q (scalarLinear M q s m)=f.hom.f q ((τ.app BM).f q m) :=
      congrArg (fun z => f.hom.f q z) (leftElementAction_component M q s m).symm
    _=(τ.app BN).f q (f.hom.f q m) := h.symm
    _=scalarLinear N q s (f.hom.f q m) := leftElementAction_component N q s _

def ordinaryComplex (M : LeftModule (constantAlgebra (R := R) S)) :
    CochainComplex (ModuleCat S) ℤ where
  X q := by
    letI := componentModule M q
    exact ModuleCat.of S (M.X.X q)
  d p q := by
    letI := componentModule M p
    letI := componentModule M q
    exact ModuleCat.ofHom {
      toFun := M.X.d p q
      map_add' := (M.X.d p q).hom.map_add
      map_smul' := differential_smul M p q }
  shape p q hpq := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change M.X.d p q m=0
    rw [M.X.shape p q hpq]
    rfl
  d_comp_d' p q r _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change (M.X.d p q ≫ M.X.d q r) m=0
    rw [M.X.d_comp_d]
    rfl

def ordinaryMap {M N : LeftModule (constantAlgebra (R := R) S)} (f : M ⟶ N) :
    ordinaryComplex M ⟶ ordinaryComplex N where
  f q := by
    letI := componentModule M q
    letI := componentModule N q
    exact ModuleCat.ofHom {
      toFun := f.hom.f q
      map_add' := (f.hom.f q).hom.map_add
      map_smul' := morphism_smul f q }
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact congrArg (fun z => z m) (f.hom.comm p q)

def toOrdinary : LeftModule (constantAlgebra (R := R) S) ⥤ CochainComplex (ModuleCat S) ℤ where
  obj := ordinaryComplex
  map := ordinaryMap
  map_id M := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl

end
end MaoLuConstantModules

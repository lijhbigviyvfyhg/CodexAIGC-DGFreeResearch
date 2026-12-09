import MaoLuConstantModules.Equivalence

namespace MaoLuConstantModules
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def ordinaryForgetComponentMap (M : LeftModule (constantAlgebra (R := R) S)) (q : ℤ) :
    (restrictedComplex (R := R) (ordinaryComplex M)).X q ⟶ M.X.X q :=
  ModuleCat.ofHom
    (X := (restrictedComplex (R := R) (ordinaryComplex M)).X q) (Y := M.X.X q) {
      toFun := fun x => x
      map_add' _ _ := rfl
      map_smul' r m := scalarLinear_algebraMap M q r m }

def ordinaryForgetComponentIso (M : LeftModule (constantAlgebra (R := R) S)) (q : ℤ) :
    (restrictedComplex (R := R) (ordinaryComplex M)).X q ≅ M.X.X q := by
  letI : IsIso (ordinaryForgetComponentMap M q) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact Function.bijective_id
  exact asIso (ordinaryForgetComponentMap M q)

def ordinaryForgetIso (M : LeftModule (constantAlgebra (R := R) S)) :
    restrictedComplex (R := R) (ordinaryComplex M) ≅ M.X :=
  HomologicalComplex.Hom.isoOfComponents (ordinaryForgetComponentIso M)
    (by
      intro p q _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      rfl)

def ordinaryForgetNatIso : toOrdinary (R := R) (S := S) ⋙
    (ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      forgetModule (constantAlgebra (R := R) S) :=
  NatIso.ofComponents ordinaryForgetIso (by
    intro M N f
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl)

theorem toOrdinary_quasiIso_iff {M N : LeftModule (constantAlgebra (R := R) S)} (f : M ⟶ N) :
    QuasiIso ((toOrdinary (R := R) (S := S)).map f) ↔ QuasiIso f.hom := by
  let F := ModuleCat.restrictScalars (algebraMap R S)
  letI : F.ReflectsIsomorphisms := {
    reflects {X Y} g hg := by
      rw [ConcreteCategory.isIso_iff_bijective]
      have hb : Function.Bijective (F.map g) := by
        rw [←ConcreteCategory.isIso_iff_bijective]
        exact hg
      exact hb }
  let η := ordinaryForgetNatIso (R := R) (S := S)
  have he : Arrow.mk ((toOrdinary (R := R) (S := S) ⋙
      F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≅ Arrow.mk f.hom :=
    Arrow.isoMk (η.app M) (η.app N) (η.hom.naturality f)
  exact (quasiIso_map_iff_of_preservesHomology _ F).symm.trans
    (quasiIso_iff_of_arrow_mk_iso _ _ he)

end
end MaoLuConstantModules

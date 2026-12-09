import MaoLuKoszulEvaluation.Support.ModuleHomHomogeneousPostcomp
import MaoLuTensorAction.Support.ModuleEndAlgebra
import MaoLuTensorAction.Support.ModuleDGFunctorToModule
import MaoLuBimoduleBidual.Support.ModuleEnrichedCompositionComponents

/-! The representable Hom functor is genuinely DG over the endomorphism algebra. -/

universe u
open CategoryTheory HomologicalComplex MonoidalCategory
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleEndHom_homogeneousAction (P M : LeftModule A) (i p q : ℤ) (h : i + p = q)
    (a : aLinearCochains P P i) (z : aLinearCochains P M p) :
    homogeneousAction ((moduleEndHomFunctor P).obj M) i p q h a z =
      (i * p).negOnePow • moduleCochainComp a z h :=
  moduleEnrichedComposition_apply P P M i p q h a z

theorem moduleHomHomogeneousPostcomp_isEndLinear (P : LeftModule A)
    {M N : LeftModule A} {n : ℤ} (f : aLinearCochains M N n) :
    IsALinear (M := (moduleEndHomFunctor P).obj M) (N := (moduleEndHomFunctor P).obj N)
      (moduleHomHomogeneousPostcomp P f) := by
  intro i t h a
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.comp_v _ _ h p (p + i) q rfl (by omega), Cochain.units_smul_v,
    Cochain.comp_v _ _ (show n + i = t by omega) p (p + n) q rfl (by omega)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change moduleCochainComp
      (homogeneousAction ((moduleEndHomFunctor P).obj M) i p (p + i) (by omega) a z) f (by omega) =
    (n * i).negOnePow • homogeneousAction ((moduleEndHomFunctor P).obj N) i (p + n) q (by omega)
      a (moduleCochainComp z f rfl)
  rw [moduleEndHom_homogeneousAction, moduleEndHom_homogeneousAction]
  apply Subtype.ext
  change ((i * p).negOnePow • a.val.comp z.val (by omega)).comp f.val (by omega) =
    (n * i).negOnePow • ((i * (p + n)).negOnePow • a.val.comp (z.val.comp f.val rfl) (by omega))
  rw [Cochain.units_smul_comp, Cochain.comp_assoc _ _ _ (show i + p = p + i by omega) rfl (by omega),
    smul_smul, ← Int.negOnePow_add]
  have hs : n * i + i * (p + n) = i * p + 2 * (n * i) := by ring
  rw [hs, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

def moduleEndHomDGFunctor (P : LeftModule A) : ModuleDGFunctorToModule A (moduleEndAlgebra P) where
  toFunctor := moduleEndHomFunctor P
  mapCochain M N n := (moduleHomHomogeneousPostcompLinearMap P M N n).codRestrict
    (aLinearCochains ((moduleEndHomFunctor P).obj M) ((moduleEndHomFunctor P).obj N) n)
    (fun f => moduleHomHomogeneousPostcomp_isEndLinear P f)
  map_ofHom f := by
    apply Subtype.ext
    change moduleHomHomogeneousPostcomp P (strictMapToModuleCocycle f).val =
      Cochain.ofHom (eHomWhiskerLeft (Complex.{u,u} R) P f)
    rw [moduleEnrichedHomWhiskerLeft]
    exact moduleHomHomogeneousPostcomp_ofHom P f
  map_comp f g h := Subtype.ext (moduleHomHomogeneousPostcomp_comp P f g h)
  map_differential f := Subtype.ext (moduleHomHomogeneousPostcomp_differential P f)

end DGAlgebra

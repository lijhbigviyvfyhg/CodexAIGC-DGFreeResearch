import MaoLuKoszulFunctors.HomogeneousPrecomp
import MaoLuDual.RegularVectorHom

namespace MaoLuKoszulFunctors
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

def regularHomEvaluate (N : LeftModule A) (r : ℤ) :
    aLinearCochains (regularModule A) N r →ₗ[R] N.X.X r where
  toFun f := f.val.v 0 r (zero_add r) (unitElem A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def regularHomFromValue (N : LeftModule A) (r : ℤ) (v : N.X.X r) :
    aLinearCochains (regularModule A) N r :=
  moduleCochainComp (strictMapToModuleCocycle (regularVectorInj A 1 0)).val
    (vectorFromBasis A 1 N r (fun _ => v)) (zero_add r)

theorem regularHomEvaluate_fromValue (N : LeftModule A) (r : ℤ) (v : N.X.X r) :
    regularHomEvaluate N r (regularHomFromValue N r v) = v := by
  change ((Cochain.ofHom (regularVectorInj A 1 0).hom).comp
    (vectorFromBasis A 1 N r (fun _ => v)).val (zero_add r)).v
      0 r (zero_add r) (unitElem A) = v
  rw [Cochain.comp_v _ _ (zero_add r) 0 0 r rfl (zero_add r)]
  change (vectorFromBasisCochain A 1 N r (fun _ => v)).v
    0 r (zero_add r) (regularVectorBasis A 1 0) = v
  exact congrFun (vectorEvaluate_fromBasis A 1 N r (fun _ => v)) 0

theorem regularHom_ext (N : LeftModule A) (r : ℤ)
    (f g : aLinearCochains (regularModule A) N r)
    (hfg : regularHomEvaluate N r f = regularHomEvaluate N r g) : f = g := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have hf := Cochain.congr_v (f.property p (p+r) rfl a) 0 q (by omega)
  have hg := Cochain.congr_v (g.property p (p+r) rfl a) 0 q (by omega)
  rw [Cochain.comp_v _ _ rfl 0 p q (by omega) h,Cochain.units_smul_v,
    Cochain.comp_v _ _ (by omega) 0 r q (by omega) (by omega)] at hf hg
  have hf' := congrArg (fun t => t (unitElem A)) hf
  have hg' := congrArg (fun t => t (unitElem A)) hg
  change f.val.v p q h (mulElem A p 0 p (add_zero p) a (unitElem A)) =
    (r*p).negOnePow • homogeneousAction N p r q h a (regularHomEvaluate N r f) at hf'
  change g.val.v p q h (mulElem A p 0 p (add_zero p) a (unitElem A)) =
    (r*p).negOnePow • homogeneousAction N p r q h a (regularHomEvaluate N r g) at hg'
  rw [mulElem_unit_right,hfg] at hf'
  rw [mulElem_unit_right] at hg'
  exact hf'.trans hg'.symm

def regularHomValueEquiv (N : LeftModule A) (r : ℤ) :
    aLinearCochains (regularModule A) N r ≃ₗ[R] N.X.X r :=
  LinearEquiv.ofBijective (regularHomEvaluate N r)
    ⟨fun f g h => regularHom_ext N r f g h,
      fun v => ⟨regularHomFromValue N r v,regularHomEvaluate_fromValue N r v⟩⟩

end
end MaoLuKoszulFunctors

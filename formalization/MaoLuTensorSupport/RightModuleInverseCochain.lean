import MaoLuDGSupport.RightModuleHomotopy
import MaoLuDGSupport.RightModuleCochain
import DGAlgebra.ModuleHomFunctor

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def rightModuleInverseCochainLinearMap (M N : LeftModule (oppositeAlgebra A)) (n : ℤ) :
    aLinearCochains M N n →ₗ[R]
      rightLinearCochains ((rightModuleOppositeEquivalence A).inverse.obj M)
        ((rightModuleOppositeEquivalence A).inverse.obj N) n :=
  (moduleHomPostcompCochain _ ((rightModuleOppositeEquivalence A).counitIso.inv.app N) n).comp
    (moduleHomPrecompCochain ((rightModuleOppositeEquivalence A).counitIso.hom.app M) N n)

def rightModuleInverseCochain {M N : LeftModule (oppositeAlgebra A)} {n : ℤ}
    (f : aLinearCochains M N n) := rightModuleInverseCochainLinearMap M N n f

theorem rightModuleInverseCochain_v {M N : LeftModule (oppositeAlgebra A)} {n : ℤ}
    (f : aLinearCochains M N n) (p q : ℤ) (hpq : p + n = q) :
    (rightModuleInverseCochain f).val.v p q hpq =
      ((rightModuleOppositeEquivalence A).counitIso.hom.app M).hom.f p ≫ f.val.v p q hpq ≫
        ((rightModuleOppositeEquivalence A).counitIso.inv.app N).hom.f q := by
  change (((Cochain.ofHom ((rightModuleOppositeEquivalence A).counitIso.hom.app M).hom).comp f.val
    (zero_add n)).comp (Cochain.ofHom ((rightModuleOppositeEquivalence A).counitIso.inv.app N).hom)
      (add_zero n)).v p q hpq = _
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.ofHom_v,
    Category.assoc]

theorem rightModuleInverseCochain_differential {M N : LeftModule (oppositeAlgebra A)} {n : ℤ}
    (f : aLinearCochains M N n) :
    moduleHomDifferential _ _ n (n + 1) (rightModuleInverseCochain f) =
      rightModuleInverseCochain (moduleHomDifferential M N n (n + 1) f) := by
  apply Subtype.ext
  change δ n (n + 1) (((Cochain.ofHom
      ((rightModuleOppositeEquivalence A).counitIso.hom.app M).hom).comp f.val (zero_add n)).comp
        (Cochain.ofHom ((rightModuleOppositeEquivalence A).counitIso.inv.app N).hom) (add_zero n)) = _
  rw [δ_comp_ofHom, δ_ofHom_comp]
  rfl

theorem rightModuleInverseCochain_ofHom {M N : LeftModule (oppositeAlgebra A)} (f : M ⟶ N) :
    rightModuleInverseCochain (strictMapToModuleCocycle f).val =
      (strictMapToModuleCocycle ((rightModuleToOpposite A).map
        ((rightModuleOppositeEquivalence A).inverse.map f))).val := by
  let E := rightModuleOppositeEquivalence A
  have he : E.functor.map (E.inverse.map f) =
      (E.counitIso.hom.app M ≫ f) ≫ E.counitIso.inv.app N :=
    (E.counitIso.app N).eq_comp_inv.2 (E.counitIso.hom.naturality f)
  apply Subtype.ext
  change ((Cochain.ofHom (E.counitIso.hom.app M).hom).comp (Cochain.ofHom f.hom)
      (zero_add 0)).comp (Cochain.ofHom (E.counitIso.inv.app N).hom) (add_zero 0) =
    Cochain.ofHom (E.functor.map (E.inverse.map f)).hom
  rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, he]
  rfl

theorem rightModuleInverseCochain_comp {M N P : LeftModule (oppositeAlgebra A)}
    {n m k : ℤ} (f : aLinearCochains M N n) (g : aLinearCochains N P m) (h : n + m = k) :
    rightModuleInverseCochain (moduleCochainComp f g h) =
      moduleCochainComp (rightModuleInverseCochain f) (rightModuleInverseCochain g) h := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  rw [rightModuleInverseCochain_v]
  change _ = ((rightModuleInverseCochain f).val.comp (rightModuleInverseCochain g).val h).v p q hpq
  rw [Cochain.comp_v _ _ h p (p + n) q rfl (by omega),
    rightModuleInverseCochain_v, rightModuleInverseCochain_v]
  change _ ≫ (f.val.comp g.val h).v p q hpq ≫ _ = _
  rw [Cochain.comp_v _ _ h p (p + n) q rfl (by omega)]
  have he : ((rightModuleOppositeEquivalence A).counitIso.inv.app N).hom.f (p + n) ≫
      ((rightModuleOppositeEquivalence A).counitIso.hom.app N).hom.f (p + n) = 𝟙 _ :=
    congrArg (fun t : N ⟶ N => t.hom.f (p + n))
      ((rightModuleOppositeEquivalence A).counitIso.app N).inv_hom_id
  simp only [Category.assoc]
  rw [reassoc_of% he]

end DGAlgebra

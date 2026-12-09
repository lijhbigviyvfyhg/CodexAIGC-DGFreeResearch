import MaoLuExact.Nonnegative

namespace MaoLuExact
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {K L : DGAlgebra.Complex R}

def splitCycleSection (s : L ⟶ K) (hL : L.d 0 1=0) :
    L.X 0 →ₗ[R] LinearMap.ker (K.d 0 1).hom :=
  (s.f 0).hom.codRestrict _ (fun x => by
    change K.d 0 1 (s.f 0 x)=0
    have h := congrArg (fun f : L.X 0 ⟶ K.X 1 => f x) (s.comm 0 1)
    change K.d 0 1 (s.f 0 x)=s.f 1 (L.d 0 1 x) at h
    rw [hL] at h
    change K.d 0 1 (s.f 0 x)=s.f 1 0 at h
    rw [map_zero] at h
    exact h)

theorem splitCycleSection_bijective (f : K ⟶ L) (s : L ⟶ K) (hs : s ≫ f=𝟙 L)
    (hL : L.d 0 1=0)
    (hker : ∀ x : K.X 0, K.d 0 1 x=0 → f.f 0 x=0 → x=0) :
    Function.Bijective (splitCycleSection s hL) := by
  have hsf (y : L.X 0) : f.f 0 (s.f 0 y)=y :=
    congrArg (fun g : L ⟶ L => g.f 0 y) hs
  constructor
  · intro x y h
    have he := congrArg (fun z : LinearMap.ker (K.d 0 1).hom => f.f 0 z.val) h
    change f.f 0 (s.f 0 x)=f.f 0 (s.f 0 y) at he
    rw [hsf,hsf] at he
    exact he
  · intro x
    refine ⟨f.f 0 x.val,?_⟩
    apply Subtype.ext
    change s.f 0 (f.f 0 x.val)=x.val
    have hz : x.val-s.f 0 (f.f 0 x.val)=0 := by
      apply hker
      · rw [map_sub]
        have hx : K.d 0 1 x.val=0 := x.property
        have hy : K.d 0 1 (s.f 0 (f.f 0 x.val))=0 :=
          (splitCycleSection s hL (f.f 0 x.val)).property
        rw [hx,hy,sub_self]
      · rw [map_sub,hsf,sub_self]
    exact (sub_eq_zero.mp hz).symm

theorem nonnegative_d_into_zero {K : DGAlgebra.Complex R} (hK : Nonnegative K) : K.d (-1) 0=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [hK (-1) (by decide) x,map_zero]
  rfl

/-- A chain splitting and injectivity on zero-degree cycles suffice for H⁰. -/
theorem split_section_quasiIsoAt_zero (f : K ⟶ L) (s : L ⟶ K) (hs : s ≫ f=𝟙 L)
    (hK : Nonnegative K) (hL : Nonnegative L) (hdL : L.d 0 1=0)
    (hker : ∀ x : K.X 0, K.d 0 1 x=0 → f.f 0 x=0 → x=0) : QuasiIsoAt s 0 := by
  rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
  let T := K.sc' (-1) 0 1
  let φ : L.sc' (-1) 0 1 ⟶ T :=
    (shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ) (-1) 0 1).map s
  change ShortComplex.QuasiIso φ
  apply (ShortComplex.quasiIso_iff_isIso_liftCycles φ (nonnegative_d_into_zero hL) hdL
    (nonnegative_d_into_zero hK)).2
  let l := T.liftCycles φ.τ₂ (by
    rw [φ.comm₂₃]
    change L.d 0 1 ≫ φ.τ₃=0
    rw [hdL]
    exact CategoryTheory.Limits.zero_comp)
  change IsIso l
  have hval : (l ≫ T.moduleCatCyclesIso.hom) ≫ T.moduleCatLeftHomologyData.i=φ.τ₂ := by
    simp [l,Category.assoc]
  have heq : l ≫ T.moduleCatCyclesIso.hom=ModuleCat.ofHom (splitCycleSection s hdL) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun g => g x) hval
  haveI : IsIso (l ≫ T.moduleCatCyclesIso.hom) := by
    rw [heq]
    exact (ConcreteCategory.isIso_iff_bijective _).2 (splitCycleSection_bijective f s hs hdL hker)
  exact IsIso.of_isIso_comp_right l T.moduleCatCyclesIso.hom

theorem split_augmentation_quasiIsoAt_zero (f : K ⟶ L) (s : L ⟶ K) (hs : s ≫ f=𝟙 L)
    (hK : Nonnegative K) (hL : Nonnegative L) (hdL : L.d 0 1=0)
    (hker : ∀ x : K.X 0, K.d 0 1 x=0 → f.f 0 x=0 → x=0) : QuasiIsoAt f 0 := by
  haveI := split_section_quasiIsoAt_zero f s hs hK hL hdL hker
  apply (quasiIsoAt_iff_comp_left s f 0).1
  rw [hs]
  infer_instance

end
end MaoLuExact

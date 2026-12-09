import MaoLuCompact.FiniteElements
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

namespace MaoLuCompact
open CategoryTheory Limits
open scoped DirectSum
noncomputable section
universe u v w

section Modules
variable {R : Type u} [Ring R] {I : Type v}
variable [DecidableEq I]

def cofanDesc (M : I → ModuleCat.{max u v} R) (c : Cofan M) : (⨁ i, M i) →ₗ[R] c.pt :=
  DirectSum.toModule R I c.pt (fun i => (c.inj i).hom)

theorem cofanDesc_lof (M : I → ModuleCat.{max u v} R) (c : Cofan M) (i : I) (x : M i) :
    cofanDesc M c (DirectSum.lof R I (fun i => M i) i x)=c.inj i x :=
  DirectSum.toModule_lof (ι:=I) (M:=fun i => M i) (N:=c.pt)
    (φ:=fun i => (c.inj i).hom) R i x

theorem cofanDesc_injective (M : I → ModuleCat.{max u v} R) (c : Cofan M)
    (π : ∀ i, c.pt ⟶ M i) (hself : ∀ i, c.inj i ≫ π i=𝟙 (M i))
    (hother : ∀ i j, i≠j → c.inj i ≫ π j=0) : Function.Injective (cofanDesc M c) := by
  classical
  have hp (i : I) : (π i).hom.comp (cofanDesc M c)=DirectSum.component R I (fun i => M i) i := by
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro x
    change π i (cofanDesc M c (DirectSum.lof R I (fun i => M i) j x))=
      DirectSum.component R I (fun i => M i) i (DirectSum.lof R I (fun i => M i) j x)
    rw [cofanDesc_lof,DirectSum.component.of]
    split_ifs with h
    · subst j
      exact congrArg (fun f : M i ⟶ M i => f x) (hself i)
    · exact congrArg (fun f : M j ⟶ M i => f x) (hother j i h)
  intro a b h
  apply DirectSum.ext
  intro i
  have hi := congrArg (fun x : c.pt => π i x) h
  have ha := LinearMap.congr_fun (hp i) a
  have hb := LinearMap.congr_fun (hp i) b
  exact ha.symm.trans (hi.trans hb)

theorem cofanDesc_surjective (M : I → ModuleCat.{max u v} R) (c : Cofan M)
    (hfinite : ∀ x : c.pt, ∃ t : Finset I, ∃ g : ∀ i, M i, x=∑ i ∈ t, c.inj i (g i)) :
    Function.Surjective (cofanDesc M c) := by
  classical
  intro x
  obtain ⟨t,g,hg⟩ := hfinite x
  refine ⟨∑ i ∈ t, DirectSum.lof R I (fun i => M i) i (g i),?_⟩
  rw [map_sum]
  simp_rw [cofanDesc_lof]
  exact hg.symm

def cofanIsColimitOfFinite (M : I → ModuleCat.{max u v} R) (c : Cofan M)
    (π : ∀ i, c.pt ⟶ M i) (hself : ∀ i, c.inj i ≫ π i=𝟙 (M i))
    (hother : ∀ i j, i≠j → c.inj i ≫ π j=0)
    (hfinite : ∀ x : c.pt, ∃ t : Finset I, ∃ g : ∀ i, M i, x=∑ i ∈ t, c.inj i (g i)) : IsColimit c := by
  classical
  let e : ModuleCat.of R (⨁ i, M i) ≅ c.pt :=
    (LinearEquiv.ofBijective (cofanDesc M c)
      ⟨cofanDesc_injective M c π hself hother,cofanDesc_surjective M c hfinite⟩).toModuleIso
  apply IsColimit.ofIsoColimit (ModuleCat.coproductCoconeIsColimit M)
  refine Cofan.ext e ?_
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact cofanDesc_lof M c i x

end Modules

section Category
variable {C : Type u} [Category.{max v w} C] [Preadditive C] [HasCoproducts.{w} C]

def coproductProjection {I : Type w} (Y : I → C) (i : I) : ∐ Y ⟶ Y i := by
  classical
  exact Sigma.desc (fun j => if h : j=i then eqToHom (congrArg Y h) else 0)

theorem coproductProjection_self {I : Type w} (Y : I → C) (i : I) :
    Sigma.ι Y i ≫ coproductProjection Y i=𝟙 (Y i) := by
  classical
  rw [coproductProjection,Sigma.ι_desc]
  simp

theorem coproductProjection_other {I : Type w} (Y : I → C) (i j : I) (h : i≠j) :
    Sigma.ι Y i ≫ coproductProjection Y j=0 := by
  classical
  rw [coproductProjection,Sigma.ι_desc,dif_neg h]

def homCoproductIsColimit (X : C) (hX : IsCompact.{u,max v w,w} X)
    {I : Type w} (Y : I → C) :
    IsColimit (Cofan.mk ((preadditiveCoyonedaObj X).obj (∐ Y))
      (fun i => (preadditiveCoyonedaObj X).map (Sigma.ι Y i))) := by
  classical
  let H := preadditiveCoyonedaObj X
  apply cofanIsColimitOfFinite (fun i => H.obj (Y i)) _
    (fun i => H.map (coproductProjection Y i))
  · intro i
    change H.map (Sigma.ι Y i) ≫ H.map (coproductProjection Y i)=𝟙 _
    rw [← CategoryTheory.Functor.map_comp,coproductProjection_self,CategoryTheory.Functor.map_id]
  · intro i j h
    change H.map (Sigma.ι Y i) ≫ H.map (coproductProjection Y j)=0
    rw [← CategoryTheory.Functor.map_comp,coproductProjection_other Y i j h,CategoryTheory.Functor.map_zero]
  · intro f
    exact hX I Y f

theorem hom_preservesCoproductsOfShape (X : C) (hX : IsCompact.{u,max v w,w} X) (I : Type w) :
    PreservesColimitsOfShape (Discrete I) (preadditiveCoyonedaObj X) := by
  letI : ∀ Y : I → C, PreservesColimit (Discrete.functor Y) (preadditiveCoyonedaObj X) := fun Y =>
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct Y)
      ((isColimitMapCoconeCofanMkEquiv (preadditiveCoyonedaObj X) Y (Sigma.ι Y)).symm
        (homCoproductIsColimit.{u,v,w} X hX Y))
  exact preservesColimitsOfShape_of_discrete _

theorem isCompact_of_hom_preservesCoproducts (X : C)
    (hX : ∀ I : Type w, PreservesColimitsOfShape (Discrete I) (preadditiveCoyonedaObj X)) :
    IsCompact.{u,max v w,w} X := by
  classical
  intro I Y f
  let H := preadditiveCoyonedaObj X
  letI : PreservesColimitsOfShape (Discrete I) H := hX I
  let c : Cofan (fun i => H.obj (Y i)) := Cofan.mk (H.obj (∐ Y)) (fun i => H.map (Sigma.ι Y i))
  have hc : IsColimit c := isColimitOfHasCoproductOfPreservesColimit H Y
  have hself (i : I) : c.inj i ≫ H.map (coproductProjection Y i)=𝟙 (H.obj (Y i)) := by
    change H.map (Sigma.ι Y i) ≫ H.map (coproductProjection Y i)=𝟙 _
    rw [← CategoryTheory.Functor.map_comp,coproductProjection_self,CategoryTheory.Functor.map_id]
  have hother (i j : I) (h : i≠j) : c.inj i ≫ H.map (coproductProjection Y j)=0 := by
    change H.map (Sigma.ι Y i) ≫ H.map (coproductProjection Y j)=0
    rw [← CategoryTheory.Functor.map_comp,coproductProjection_other Y i j h,CategoryTheory.Functor.map_zero]
  obtain ⟨support,hs⟩ := cofan_element_finite _ c hc
    (fun i => H.map (coproductProjection Y i)) hself hother f
  exact ⟨support,fun i => f ≫ coproductProjection Y i,(hs support (Finset.Subset.refl _)).symm⟩

theorem isCompact_iff_hom_preservesCoproducts (X : C) :
    IsCompact.{u,max v w,w} X ↔
      ∀ I : Type w, PreservesColimitsOfShape (Discrete I) (preadditiveCoyonedaObj X) :=
  ⟨fun h I => hom_preservesCoproductsOfShape.{u,v,w} X h I,
    isCompact_of_hom_preservesCoproducts.{u,v,w} X⟩

end Category
end
end MaoLuCompact

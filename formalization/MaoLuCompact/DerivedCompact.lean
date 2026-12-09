import MaoLuCompact.ModuleSupport
import MaoLuDGSupport.ModuleDerivedCoproductComparison

namespace MaoLuCompact
open CategoryTheory HomologicalComplex Limits DGAlgebra MaoLuDual
noncomputable section
universe u v w
variable {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C]

def coproductFamilyIso {I : Type u} {X Y : I → C} (e : ∀ i, X i ≅ Y i) : ∐ X ≅ ∐ Y where
  hom := Sigma.desc (fun i => (e i).hom ≫ Sigma.ι Y i)
  inv := Sigma.desc (fun i => (e i).inv ≫ Sigma.ι X i)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc,Sigma.ι_desc,Category.assoc,Sigma.ι_desc,← Category.assoc]
    simp only [Iso.hom_inv_id,Category.id_comp,Category.comp_id]
  inv_hom_id := by
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc,Sigma.ι_desc,Category.assoc,Sigma.ι_desc,← Category.assoc]
    simp only [Iso.inv_hom_id,Category.id_comp,Category.comp_id]

theorem coproductFamilyIso_ι {I : Type u} {X Y : I → C} (e : ∀ i, X i ≅ Y i) (i : I) :
    Sigma.ι X i ≫ (coproductFamilyIso e).hom=(e i).hom ≫ Sigma.ι Y i := Sigma.ι_desc _ _

variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem compact_of_strict_finite_support (Q : LeftModule A ⥤ C) [Q.Additive] [Q.EssSurj]
    (P : LeftModule A)
    (hfull : ∀ N : LeftModule A, Function.Surjective (fun f : P ⟶ N => Q.map f))
    (hcoprod : ∀ (I : Type u) (M : I → LeftModule A),
      IsColimit (Cofan.mk (Q.obj (moduleCoproduct M)) (fun i => Q.map (moduleCoproductι M i))))
    (hfinite : ∀ (I : Type u) (M : I → LeftModule A) (f : P ⟶ moduleCoproduct M),
      ∃ support : Finset I, f=∑ i ∈ support, (f ≫ moduleProjection M i) ≫ moduleCoproductι M i) :
    IsCompact.{v,w,u} (Q.obj P) := by
  classical
  intro I Y f
  let M : I → LeftModule A := fun i => Q.objPreimage (Y i)
  let e : ∀ i, Q.obj (M i) ≅ Y i := fun i => Q.objObjPreimageIso (Y i)
  let e0 : Q.obj (moduleCoproduct M) ≅ ∐ fun i => Q.obj (M i) :=
    (hcoprod I M).coconePointUniqueUpToIso (coproductIsCoproduct _)
  let et : Q.obj (moduleCoproduct M) ≅ ∐ Y := e0 ≪≫ coproductFamilyIso e
  have hι0 (i : I) : Q.map (moduleCoproductι M i) ≫ e0.hom=Sigma.ι (fun i => Q.obj (M i)) i :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (hcoprod I M) (coproductIsCoproduct _) ⟨i⟩
  have hι (i : I) : Q.map (moduleCoproductι M i) ≫ et.hom=(e i).hom ≫ Sigma.ι Y i := by
    change Q.map (moduleCoproductι M i) ≫ e0.hom ≫ (coproductFamilyIso e).hom=_
    rw [← Category.assoc,hι0,coproductFamilyIso_ι]
  obtain ⟨a,ha⟩ := hfull (moduleCoproduct M) (f ≫ et.inv)
  change Q.map a=f ≫ et.inv at ha
  obtain ⟨support,hs⟩ := hfinite I M a
  refine ⟨support,fun i => Q.map (a ≫ moduleProjection M i) ≫ (e i).hom,?_⟩
  calc
    f=Q.map a ≫ et.hom := by rw [ha]; simp
    _=Q.map (∑ i ∈ support, (a ≫ moduleProjection M i) ≫ moduleCoproductι M i) ≫ et.hom := by rw [← hs]
    _=∑ i ∈ support, (Q.map (a ≫ moduleProjection M i) ≫ (e i).hom) ≫ Sigma.ι Y i := by
      simp only [Functor.map_sum,Functor.map_comp,Preadditive.sum_comp,Category.assoc,hι]

theorem kprojective_strict_to_derived_surjective (P : LeftModule A) (hP : IsKProjective P)
    (N : LeftModule A) :
    Function.Surjective (fun f : P ⟶ N => (strictToHomotopyDerived A).map f) := by
  intro f
  obtain ⟨g,hg⟩ := (homotopyToDerived_map_bijective_of_KProjective A ((isKProjective_iff P).1 hP)).2 f
  obtain ⟨a,rfl⟩ := (toModuleHomotopy A).map_surjective g
  exact ⟨a,hg⟩

theorem finiteCell_derived_compact {n : ℕ} (S : FiniteCellData A n) :
    IsCompact.{u+1,u+1,u} ((strictToHomotopyDerived A).obj S.source) := by
  letI : (strictToHomotopyDerived A).EssSurj :=
    inferInstanceAs ((toModuleHomotopy A ⋙ homotopyToDerived A).EssSurj)
  exact compact_of_strict_finite_support (strictToHomotopyDerived A) S.source
    (kprojective_strict_to_derived_surjective S.source S.isKProjective_source)
    (fun _ M => strictDerivedModuleCoproductIsColimit A M)
    (fun _ M f => finiteCell_strict_finite_support S M f)

end
end MaoLuCompact

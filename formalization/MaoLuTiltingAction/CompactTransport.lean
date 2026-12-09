import MaoLuTiltingAction.DPicAction

namespace MaoLuTiltingAction
open CategoryTheory CategoryTheory.Limits MaoLuCompact DGAlgebra
noncomputable section
universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasCoproducts.{w} C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasCoproducts.{w} D]

theorem compact_map_equivalence (E : C ≌ D) [E.functor.Additive] {X : C}
    (hX : MaoLuCompact.IsCompact.{u₁,v₁,w} X) : MaoLuCompact.IsCompact.{u₂,v₂,w} (E.functor.obj X) := by
  classical
  intro I Y f
  let F := E.functor
  let Z : I→C := fun i => E.inverse.obj (Y i)
  let es : ∀ i, F.obj (Z i) ≅ Y i := fun i => E.counitIso.app (Y i)
  let c := isColimitOfHasCoproductOfPreservesColimit F Z
  let e0 : F.obj (∐ Z) ≅ ∐ fun i => F.obj (Z i) := c.coconePointUniqueUpToIso (coproductIsCoproduct _)
  let et := e0 ≪≫ coproductFamilyIso es
  have hι0 (i : I) : F.map (Sigma.ι Z i) ≫ e0.hom=Sigma.ι (fun i => F.obj (Z i)) i :=
    IsColimit.comp_coconePointUniqueUpToIso_hom c (coproductIsCoproduct _) ⟨i⟩
  have hι (i : I) : F.map (Sigma.ι Z i) ≫ et.hom=(es i).hom ≫ Sigma.ι Y i := by
    change F.map (Sigma.ι Z i) ≫ (e0.hom ≫ (coproductFamilyIso es).hom)=_
    rw [←Category.assoc,hι0,coproductFamilyIso_ι]
  obtain ⟨a,ha⟩ := F.map_surjective (f ≫ et.inv)
  obtain ⟨t,g,hg⟩ := hX I Z a
  refine ⟨t,fun i => F.map (g i) ≫ (es i).hom,?_⟩
  calc
    f=F.map a ≫ et.hom := by rw [ha]; simp
    _=F.map (∑ i ∈ t, g i ≫ Sigma.ι Z i) ≫ et.hom := by rw [←hg]
    _=∑ i ∈ t, (F.map (g i) ≫ (es i).hom) ≫ Sigma.ι Y i := by
      simp only [Functor.map_sum,Functor.map_comp,Preadditive.sum_comp,Category.assoc,hι]

variable {k : Type} [Field k]

instance dpicModuleEquivalence_additive (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A) :
    (dpicModuleEquivalence A x).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

theorem dpicModule_preserves_compact (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A)
    (X : Derived A) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    MaoLuCompact.IsCompact.{1,1,0} ((dpicModuleEquivalence A x).functor.obj X) :=
  compact_map_equivalence (dpicModuleEquivalence A x) hX

end
end MaoLuTiltingAction

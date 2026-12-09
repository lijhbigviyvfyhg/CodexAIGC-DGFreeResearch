import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Ring.Equiv

namespace MaoLuRightActions
open CategoryTheory
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]

def functorEndRingHom (F : C⥤D) [F.Additive] (X : C) : End X→+*End (F.obj X) where
  toFun := F.map
  map_one' := F.map_id X
  map_mul' f g := F.map_comp g f
  map_zero' := F.map_zero X X
  map_add' _ _ := F.map_add

def functorEndRingEquiv (F : C⥤D) [F.Additive] [F.Full] [F.Faithful] (X : C) :
    End X≃+*End (F.obj X) :=
  RingEquiv.ofBijective (functorEndRingHom F X) ⟨F.map_injective,F.map_surjective⟩

def isoEndRingEquiv {X Y : C} (e : X≅Y) : End X≃+*End Y where
  toFun f := e.inv≫f≫e.hom
  invFun g := e.hom≫g≫e.inv
  left_inv f := by simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id]
  right_inv g := by simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  map_mul' f g := by
    change e.inv≫(g≫f)≫e.hom=(e.inv≫g≫e.hom)≫(e.inv≫f≫e.hom)
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
  map_add' f g := by
    change e.inv≫(f+g)≫e.hom=(e.inv≫f≫e.hom)+(e.inv≫g≫e.hom)
    rw [Preadditive.add_comp,Preadditive.comp_add]

@[simp] theorem functorEndRingEquiv_apply (F : C⥤D) [F.Additive] [F.Full] [F.Faithful]
    (X : C) (f : End X) : functorEndRingEquiv F X f=F.map f := rfl

end
end MaoLuRightActions

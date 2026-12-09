import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.Functor

namespace MaoLuKoszulPerfect
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
variable {C D : Type*} [Category C] [Category D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated] (τ : F ⟶ G) [NatTrans.CommShift τ ℤ]

def componentIsoProperty : ObjectProperty C := fun X => IsIso (τ.app X)

instance componentIsoProperty_isoClosed : (componentIsoProperty τ).IsClosedUnderIsomorphisms where
  of_iso e hX := (NatTrans.isIso_app_iff_of_iso τ e).1 hX

instance componentIsoProperty_zero : (componentIsoProperty τ).ContainsZero where
  exists_zero := ⟨0,isZero_zero C,by
    have hF := F.map_isZero (isZero_zero C)
    have hG := G.map_isZero (isZero_zero C)
    change IsIso (τ.app 0)
    have he : τ.app 0 = (hF.iso hG).hom := hF.eq_of_src _ _
    rw [he]
    infer_instance⟩

instance componentIsoProperty_shift : (componentIsoProperty τ).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨by
    intro X hX
    letI : IsIso (τ.app X) := hX
    change IsIso (τ.app (X⟦n⟧))
    rw [NatTrans.app_shift]
    infer_instance⟩

def componentTriangleMap (T : Triangle C) : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T where
  hom₁ := τ.app T.obj₁
  hom₂ := τ.app T.obj₂
  hom₃ := τ.app T.obj₃
  comm₁ := τ.naturality T.mor₁
  comm₂ := τ.naturality T.mor₂
  comm₃ := by
    change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
        (CategoryTheory.shiftFunctor D (1 : ℤ)).map (τ.app T.obj₁) =
      τ.app T.obj₃ ≫ (G.map T.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁)
    rw [Category.assoc,NatTrans.shift_app_comm,← Category.assoc,τ.naturality,Category.assoc]

instance componentIsoProperty_triangulated : (componentIsoProperty τ).IsTriangulated where
  ext₂' T hT h₁ h₃ := by
    apply (componentIsoProperty τ).le_isoClosure
    exact isIso₂_of_isIso₁₃ (componentTriangleMap τ T)
      (F.map_distinguished T hT) (G.map_distinguished T hT) h₁ h₃

end
end MaoLuKoszulPerfect

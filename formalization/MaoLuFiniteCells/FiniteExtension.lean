import MaoLuFiniteCells.FiniteFactor

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
noncomputable section
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Actual finite-extension factorization. The cone of the map into the
finite quotient retains the relation needed for a genuine lift. -/
theorem compactFactor_triangle_middle (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    (hP : ∀ Z, P Z → MaoLuCompact.IsCompact.{u,v,w} Z)
    (T : Triangle C) (hT : T∈distTriang C)
    (hA : CompactFactor.{u,v,w} P T.obj₁)
    (hA₁ : CompactFactor.{u,v,w} P (T.obj₁⟦(1 : ℤ)⟧))
    (hB : CompactFactor.{u,v,w} P T.obj₃) :
    CompactFactor.{u,v,w} P T.obj₂ := by
  intro X hX f
  obtain ⟨F,hF,u,v,huv⟩ := hB X hX (f≫T.mor₂)
  obtain ⟨Z,z,ξ,hU⟩ := distinguished_cocone_triangle u
  let U := Triangle.mk u z ξ
  have hZ : MaoLuCompact.IsCompact.{u,v,w} Z := compact_triangle_third U hU hX (hP F hF)
  have hδ : u≫(v≫T.mor₃)=0 := by
    rw [←Category.assoc,huv,Category.assoc,comp_distTriang_mor_zero₂₃ _ hT,comp_zero]
  obtain ⟨δ,hδ⟩ := U.yoneda_exact₂ hU (v≫T.mor₃) hδ
  obtain ⟨G,hG,a,b,hab⟩ := hA₁ Z hZ δ
  obtain ⟨H,s,η,hV⟩ := distinguished_cocone_triangle (z≫a)
  let V := Triangle.mk (z≫a) s η
  let W := V.invRotate
  have hW : W∈distTriang C := inv_rot_of_distTriang V hV
  have hWfinite : P W.obj₁ := P.ext_of_isTriangulatedClosed₁ W hW hF hG
  have huz : u≫(z≫a)=0 := by
    rw [←Category.assoc]
    change (U.mor₁≫U.mor₂)≫a=0
    rw [comp_distTriang_mor_zero₁₂ _ hU,zero_comp]
  obtain ⟨j,hj⟩ := W.coyoneda_exact₂ hW u huz
  have hw : W.mor₁≫(v≫T.mor₃)=0 := by
    rw [hδ,←hab]
    change W.mor₁≫(z≫(a≫b))=0
    rw [←Category.assoc z a b,←Category.assoc W.mor₁ (z≫a) b]
    change (W.mor₁≫W.mor₂)≫b=0
    rw [comp_distTriang_mor_zero₁₂ _ hW,zero_comp]
  obtain ⟨r,hr⟩ := T.coyoneda_exact₃ hT (W.mor₁≫v) (by simpa only [Category.assoc] using hw)
  have hz : (f-j≫r)≫T.mor₂=0 := by
    rw [Preadditive.sub_comp,sub_eq_zero,Category.assoc,←hr,←Category.assoc,←hj,huv]
  obtain ⟨c,hc⟩ := T.coyoneda_exact₂ hT (f-j≫r) hz
  have hfirst : FactorsThrough P (j≫r) := ⟨W.obj₁,hWfinite,j,r,rfl⟩
  have hsecond := factorsThrough_postcomp (hA X hX c) T.mor₁
  have htotal := factorsThrough_add P hfirst hsecond
  have heq : (j≫r)+c≫T.mor₁=f := by rw [←hc]; abel
  rwa [heq] at htotal

end
end MaoLuFiniteCells

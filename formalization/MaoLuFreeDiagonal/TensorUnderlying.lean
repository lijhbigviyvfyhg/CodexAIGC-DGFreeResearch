import MaoLuFreeDiagonal.HomogeneousWords

namespace MaoLuFreeDiagonal
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 250000

abbrev RawTensor (R : Type) [CommRing R] := MaoLuResolution.A R ⊗[R] MaoLuResolution.A R

def tensorUnderlying (D : DGData R) (q : ℤ) :
    (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q →ₗ[R] RawTensor R :=
  (mapBifunctorDesc (K₁:=(dgAlgebra D).X) (K₂:=(dgAlgebra D).X)
    (F:=curriedTensor (ModuleCat R)) (c:=ComplexShape.up ℤ)
    (A:=ModuleCat.of R (RawTensor R)) (j:=q)
    (fun i j _ => ModuleCat.ofHom (TensorProduct.map (zAlgPiece R i).subtype (zAlgPiece R j).subtype))).hom

theorem tensorUnderlying_tmul (D : DGData R) (i j q : ℤ) (h : i+j=q)
    (a : zAlgPiece R i) (b : zAlgPiece R j) :
    tensorUnderlying D q (tmul (dgAlgebra D).X (dgAlgebra D).X i j q h a b)=a.val ⊗ₜ[R] b.val := by
  change ((ιTensorObj (dgAlgebra D).X (dgAlgebra D).X i j q h) ≫
    mapBifunctorDesc (K₁:=(dgAlgebra D).X) (K₂:=(dgAlgebra D).X)
      (F:=curriedTensor (ModuleCat R)) (c:=ComplexShape.up ℤ)
      (A:=ModuleCat.of R (RawTensor R)) (j:=q)
      (fun i j _ => ModuleCat.ofHom (TensorProduct.map (zAlgPiece R i).subtype (zAlgPiece R j).subtype))).hom
        (a ⊗ₜ[R] b)=_
  rw [ι_mapBifunctorDesc]
  rfl

def wordTensor (D : DGData R) (u v : List (Fin 3)) (q : ℤ)
    (h : (u.length:ℤ)+(v.length:ℤ)=q) : (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q :=
  tmul (dgAlgebra D).X (dgAlgebra D).X u.length v.length q h
    (homogeneousWord R u u.length rfl) (homogeneousWord R v v.length rfl)

def nativeTensorLift (D : DGData R) (q : ℤ) : RawTensor R →ₗ[R]
    (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q :=
  TensorProduct.lift (wordLinear (R:=R) (fun u : List (Fin 3) =>
    wordLinear (R:=R) (fun v : List (Fin 3) =>
      if h : (u.length:ℤ)+(v.length:ℤ)=q then wordTensor D u v q h else 0)))

theorem nativeTensorLift_word (D : DGData R) (u v : List (Fin 3)) (q : ℤ)
    (h : (u.length:ℤ)+(v.length:ℤ)=q) :
    nativeTensorLift D q (word R u ⊗ₜ[R] word R v)=wordTensor D u v q h := by
  simp only [nativeTensorLift,TensorProduct.lift.tmul,wordLinear_word,dif_pos h]

theorem nativeTensorLift_homogeneous (D : DGData R) (i j q : ℤ) (h : i+j=q)
    (a : zAlgPiece R i) (b : zAlgPiece R j) :
    nativeTensorLift D q (a.val ⊗ₜ[R] b.val)=tmul (dgAlgebra D).X (dgAlgebra D).X i j q h a b := by
  refine homogeneous_word_induction i (fun a => ∀ b : zAlgPiece R j,
    nativeTensorLift D q (a.val ⊗ₜ[R] b.val)=tmul (dgAlgebra D).X (dgAlgebra D).X i j q h a b)
      ?_ ?_ ?_ ?_ a b
  · intro b
    change nativeTensorLift D q (0 ⊗ₜ[R] b.val)=tmul (dgAlgebra D).X (dgAlgebra D).X i j q h 0 b
    rw [TensorProduct.zero_tmul,map_zero,tmul_zero_left]
  · intro u hu b
    refine homogeneous_word_induction j (fun b =>
      nativeTensorLift D q ((homogeneousWord R u i hu).val ⊗ₜ[R] b.val)=
        tmul (dgAlgebra D).X (dgAlgebra D).X i j q h (homogeneousWord R u i hu) b)
          ?_ ?_ ?_ ?_ b
    · change nativeTensorLift D q (word R u ⊗ₜ[R] 0)=
        tmul (dgAlgebra D).X (dgAlgebra D).X i j q h (homogeneousWord R u i hu) 0
      rw [TensorProduct.tmul_zero,map_zero,tmul_zero_right]
    · intro v hv
      subst i
      subst j
      rw [homogeneousWord_val,homogeneousWord_val,nativeTensorLift_word D u v q h]
      rfl
    · intro b c hb hc
      simp only [homogeneousWord_val] at hb hc
      change nativeTensorLift D q (word R u ⊗ₜ[R] (b.val+c.val))=_
      rw [TensorProduct.tmul_add,map_add,hb,hc,tmul_add_right]
    · intro r b hb
      simp only [homogeneousWord_val] at hb
      change nativeTensorLift D q (word R u ⊗ₜ[R] (r • b.val))=_
      rw [TensorProduct.tmul_smul,map_smul,hb,tmul_smul_right]
  · intro a c ha hc b
    change nativeTensorLift D q ((a.val+c.val) ⊗ₜ[R] b.val)=_
    rw [TensorProduct.add_tmul,map_add,ha b,hc b,tmul_add_left]
  · intro r a ha b
    change nativeTensorLift D q ((r • a.val) ⊗ₜ[R] b.val)=_
    rw [← TensorProduct.smul_tmul',map_smul,ha b,tmul_smul_left]

theorem nativeTensorLift_underlying (D : DGData R) (q : ℤ) :
    (nativeTensorLift D q).comp (tensorUnderlying D q)=LinearMap.id := by
  apply tensor_component_ext (K:=(dgAlgebra D).X) (L:=(dgAlgebra D).X)
  intro i j h a b
  change nativeTensorLift D q (tensorUnderlying D q (tmul (dgAlgebra D).X (dgAlgebra D).X i j q h a b))=_
  rw [tensorUnderlying_tmul]
  exact nativeTensorLift_homogeneous D i j q h a b

theorem tensorUnderlying_injective (D : DGData R) (q : ℤ) : Function.Injective (tensorUnderlying D q) := by
  intro x y h
  have he := congrArg (nativeTensorLift D q) h
  have hx := LinearMap.congr_fun (nativeTensorLift_underlying D q) x
  have hy := LinearMap.congr_fun (nativeTensorLift_underlying D q) y
  exact hx.symm.trans (he.trans hy)

end
end MaoLuFreeDiagonal

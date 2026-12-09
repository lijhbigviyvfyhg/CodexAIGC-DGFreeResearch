import DGAlgebra.GradedAction

namespace MaoLuBimod
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def tmul (K L : Complex R) (i j q : ℤ) (h : i+j=q) (a : K.X i) (b : L.X j) :
    (K ⊗ L).X q := ιTensorObj K L i j q h (a ⊗ₜ[R] b)

@[simp] theorem tmul_zero_left (K L : Complex R) (i j q : ℤ) (h : i+j=q) (b : L.X j) :
    tmul K L i j q h 0 b=0 := by simp [tmul]
@[simp] theorem tmul_zero_right (K L : Complex R) (i j q : ℤ) (h : i+j=q) (a : K.X i) :
    tmul K L i j q h a 0=0 := by simp [tmul]
@[simp] theorem tmul_add_left (K L : Complex R) (i j q : ℤ) (h : i+j=q) (a a' : K.X i) (b : L.X j) :
    tmul K L i j q h (a+a') b=tmul K L i j q h a b+tmul K L i j q h a' b := by simp [tmul,TensorProduct.add_tmul]
@[simp] theorem tmul_add_right (K L : Complex R) (i j q : ℤ) (h : i+j=q) (a : K.X i) (b b' : L.X j) :
    tmul K L i j q h a (b+b')=tmul K L i j q h a b+tmul K L i j q h a b' := by simp [tmul,TensorProduct.tmul_add]

@[simp] theorem tmul_units_left (K L : Complex R) (i j q : ℤ) (h : i+j=q)
    (s : ℤˣ) (a : K.X i) (b : L.X j) : tmul K L i j q h (s • a) b=s • tmul K L i j q h a b := by
  simp [tmul,Units.smul_def,← TensorProduct.smul_tmul']

@[simp] theorem tmul_units_right (K L : Complex R) (i j q : ℤ) (h : i+j=q)
    (s : ℤˣ) (a : K.X i) (b : L.X j) : tmul K L i j q h a (s • b)=s • tmul K L i j q h a b := by
  simp [tmul,Units.smul_def,TensorProduct.tmul_smul]

@[simp] theorem tmul_smul_left (K L : Complex R) (i j q : ℤ) (h : i+j=q)
    (s : R) (a : K.X i) (b : L.X j) : tmul K L i j q h (s • a) b=s • tmul K L i j q h a b := by
  simp [tmul,← TensorProduct.smul_tmul']

@[simp] theorem tmul_smul_right (K L : Complex R) (i j q : ℤ) (h : i+j=q)
    (s : R) (a : K.X i) (b : L.X j) : tmul K L i j q h a (s • b)=s • tmul K L i j q h a b := by
  simp [tmul,TensorProduct.tmul_smul]

theorem tensor_component_ext {K L : Complex R} {q : ℤ}
    {N : Type u} [AddCommGroup N] [Module R N]
    {f g : (K ⊗ L).X q →ₗ[R] N}
    (h : ∀ (i j : ℤ) (hij : i+j=q) (a : K.X i) (b : L.X j),
      f (tmul K L i j q hij a b)=g (tmul K L i j q hij a b)) : f=g := by
  have he : ModuleCat.ofHom f=ModuleCat.ofHom g := by
    apply mapBifunctor.hom_ext (K₁:=K) (K₂:=L) (F:=curriedTensor (ModuleCat R)) (c:=ComplexShape.up ℤ)
    intro i j hij
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    exact h i j hij a b
  exact congrArg ModuleCat.Hom.hom he

theorem tensor_induction (K L : Complex R) (q : ℤ) (P : (K ⊗ L).X q → Prop)
    (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (s : R) x, P x → P (s • x))
    (ht : ∀ (i j : ℤ) (h : i+j=q) (a : K.X i) (b : L.X j), P (tmul K L i j q h a b)) :
    ∀ x, P x := by
  let S : Submodule R ((K ⊗ L).X q) := {
    carrier := P
    zero_mem' := h0
    add_mem' := fun hx hy => ha _ _ hx hy
    smul_mem' := fun s _ hx => hs s _ hx }
  have hz : S.mkQ=0 := tensor_component_ext (fun i j h a b => by
    exact (Submodule.Quotient.mk_eq_zero S).2 (ht i j h a b))
  intro x
  exact (Submodule.Quotient.mk_eq_zero S).1 (LinearMap.congr_fun hz x)

theorem tensor_hom_ext {K L N : Complex R} {f g : K ⊗ L ⟶ N}
    (h : ∀ (i j q : ℤ) (hij : i+j=q) (a : K.X i) (b : L.X j),
      f.f q (tmul K L i j q hij a b)=g.f q (tmul K L i j q hij a b)) : f=g := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply mapBifunctor.hom_ext (K₁:=K) (K₂:=L) (F:=curriedTensor (ModuleCat R)) (c:=ComplexShape.up ℤ)
  intro i j hij
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  exact h i j q hij a b

theorem tmul_map {K L N P : Complex R} (f : K ⟶ N) (g : L ⟶ P)
    (i j q : ℤ) (h : i+j=q) (a : K.X i) (b : L.X j) :
    (f ⊗ₘ g).f q (tmul K L i j q h a b)=tmul N P i j q h (f.f i a) (g.f j b) := by
  have he := congrArg (fun s : K.X i ⊗ L.X j ⟶ (N ⊗ P).X q => s (a ⊗ₜ[R] b))
    (ι_mapBifunctorMap f g (curriedTensor (ModuleCat R)) (ComplexShape.up ℤ) i j q h)
  simpa only [tmul,ModuleCat.comp_apply,ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,ModuleCat.MonoidalCategory.tensorHom_tmul] using he

theorem tmul_whiskerLeft (K : Complex R) {L N : Complex R} (f : L ⟶ N)
    (i j q : ℤ) (h : i+j=q) (a : K.X i) (b : L.X j) :
    (K ◁ f).f q (tmul K L i j q h a b)=tmul K N i j q h a (f.f j b) :=
  tmul_map (𝟙 K) f i j q h a b

theorem tmul_whiskerRight {K N : Complex R} (f : K ⟶ N) (L : Complex R)
    (i j q : ℤ) (h : i+j=q) (a : K.X i) (b : L.X j) :
    (f ▷ L).f q (tmul K L i j q h a b)=tmul N L i j q h (f.f i a) b :=
  tmul_map f (𝟙 L) i j q h a b

theorem tmul_d (K L : Complex R) (i j q s : ℤ) (h : i+j=q) (hs : q+1=s)
    (a : K.X i) (b : L.X j) :
    (K ⊗ L).d q s (tmul K L i j q h a b)=
      tmul K L (i+1) j s (by omega) (K.d i (i+1) a) b+
      i.negOnePow • tmul K L i (j+1) s (by omega) a (L.d j (j+1) b) := by
  have he := congrArg (fun f : K.X i ⊗ L.X j ⟶ (K ⊗ L).X s => f (a ⊗ₜ[R] b))
    (ιTensorObj_d K L i j q s h hs)
  simpa [tmul,ModuleCat.comp_apply,ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,Units.smul_def] using he

theorem tmul_assoc_hom (K L N : Complex R) (i j k q : ℤ) (h : i+j+k=q)
    (a : K.X i) (b : L.X j) (c : N.X k) :
    (α_ K L N).hom.f q (tmul (K ⊗ L) N (i+j) k q h (tmul K L i j (i+j) rfl a b) c)=
      tmul K (L ⊗ N) i (j+k) q (by omega) a (tmul L N j k (j+k) rfl b c) := by
  have he := congrArg (fun f : (K.X i ⊗ L.X j) ⊗ N.X k ⟶ (K ⊗ (L ⊗ N)).X q =>
      f ((a ⊗ₜ[R] b) ⊗ₜ[R] c)) (ιTensorObj_associator_hom K L N i j k q h)
  simpa [tmul,ModuleCat.comp_apply,ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] using he

theorem tmul_assoc_inv (K L N : Complex R) (i j k q : ℤ) (h : i+j+k=q)
    (a : K.X i) (b : L.X j) (c : N.X k) :
    (α_ K L N).inv.f q (tmul K (L ⊗ N) i (j+k) q (by omega) a (tmul L N j k (j+k) rfl b c))=
      tmul (K ⊗ L) N (i+j) k q h (tmul K L i j (i+j) rfl a b) c := by
  have he := congrArg (fun f : K.X i ⊗ (L.X j ⊗ N.X k) ⟶ ((K ⊗ L) ⊗ N).X q =>
      f (a ⊗ₜ[R] (b ⊗ₜ[R] c))) (ιTensorObj_associator_inv K L N i j k q h)
  simpa [tmul,ModuleCat.comp_apply,ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] using he

theorem tensor3_hom_ext {K L N P : Complex R} {f g : (K ⊗ L) ⊗ N ⟶ P}
    (h : ∀ (i j k q : ℤ) (hijk : i+j+k=q) (a : K.X i) (b : L.X j) (c : N.X k),
      f.f q (tmul (K ⊗ L) N (i+j) k q hijk (tmul K L i j (i+j) rfl a b) c)=
      g.f q (tmul (K ⊗ L) N (i+j) k q hijk (tmul K L i j (i+j) rfl a b) c)) : f=g := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply mapBifunctor₁₂.hom_ext (F₁₂:=curriedTensor (ModuleCat R)) (G:=curriedTensor (ModuleCat R))
    (K₁:=K) (K₂:=L) (K₃:=N) (c₁₂:=ComplexShape.up ℤ) (c₄:=ComplexShape.up ℤ)
  intro i j k hijk
  rw [mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ i j k (i+j) q rfl hijk]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro ab c
  refine TensorProduct.induction_on ab ?_ ?_ ?_
  · simp
  · intro a b; exact h i j k q hijk a b c
  · intro x y hx hy; simp only [TensorProduct.add_tmul,map_add,hx,hy]

theorem tmul_assoc_hom' (K L N : Complex R) (i j k p q : ℤ) (hp : i+j=p) (h : p+k=q)
    (a : K.X i) (b : L.X j) (c : N.X k) :
    (α_ K L N).hom.f q (tmul (K ⊗ L) N p k q h (tmul K L i j p hp a b) c)=
      tmul K (L ⊗ N) i (j+k) q (by omega) a (tmul L N j k (j+k) rfl b c) := by
  subst p
  exact tmul_assoc_hom K L N i j k q h a b c

theorem tmul_assoc_inv' (K L N : Complex R) (i j k p q : ℤ) (hp : j+k=p) (h : i+p=q)
    (a : K.X i) (b : L.X j) (c : N.X k) :
    (α_ K L N).inv.f q (tmul K (L ⊗ N) i p q h a (tmul L N j k p hp b c))=
      tmul (K ⊗ L) N (i+j) k q (by omega) (tmul K L i j (i+j) rfl a b) c := by
  subst p
  exact tmul_assoc_inv K L N i j k q (by omega) a b c

theorem tmul_nested_right_congr (K L N : Complex R) (i j k p p' q : ℤ)
    (h : i+j+k=q) (hp : j+k=p) (hp' : j+k=p')
    (a : K.X i) (b : L.X j) (c : N.X k) :
    tmul K (L ⊗ N) i p q (by omega) a (tmul L N j k p hp b c)=
      tmul K (L ⊗ N) i p' q (by omega) a (tmul L N j k p' hp' b c) := by
  have he : p=p' := hp.symm.trans hp'
  cases he
  rfl

theorem tmul_nested_left_congr (K L N : Complex R) (i j k p p' q : ℤ)
    (h : i+j+k=q) (hp : i+j=p) (hp' : i+j=p')
    (a : K.X i) (b : L.X j) (c : N.X k) :
    tmul (K ⊗ L) N p k q (by omega) (tmul K L i j p hp a b) c=
      tmul (K ⊗ L) N p' k q (by omega) (tmul K L i j p' hp' a b) c := by
  have he : p=p' := hp.symm.trans hp'
  cases he
  rfl

end
end MaoLuBimod

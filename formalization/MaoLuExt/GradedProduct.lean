import MaoLuExt.ZComplex

namespace MaoLuExt
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
variable {R : Type} [CommRing R]

/-- Component data for an internal associative DG algebra. All tensor signs
and all unit/associativity identities are retained in the constructor. -/
structure GradedProduct (K : DGAlgebra.Complex R) where
  unit : 𝟙_ (DGAlgebra.Complex R) ⟶ K
  component (i j q : ℤ) (h : i+j=q) : K.X i ⊗ K.X j ⟶ K.X q
  comm_d (i j q : ℤ) (h : i+j+1=q) :
    component i j (i+j) rfl ≫ K.d (i+j) q =
      (K.d i (i+1) ▷ K.X j) ≫ component (i+1) j q (by omega) +
      i.negOnePow • ((K.X i ◁ K.d j (j+1)) ≫ component i (j+1) q (by omega))
  left_unit (j : ℤ) :
    (λ_ (K.X j)).inv ≫
      (((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ≫ unit.f 0) ▷ K.X j) ≫
        component 0 j j (zero_add j) = 𝟙 _
  right_unit (i : ℤ) :
    (ρ_ (K.X i)).inv ≫
      (K.X i ◁ ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ≫ unit.f 0)) ≫
        component i 0 i (add_zero i) = 𝟙 _
  assoc (i j k q : ℤ) (h : i+j+k=q) :
    (component i j (i+j) rfl ▷ K.X k) ≫ component (i+j) k q h =
      (α_ (K.X i) (K.X j) (K.X k)).hom ≫
        (K.X i ◁ component j k (j+k) rfl) ≫ component i (j+k) q (by omega)

namespace GradedProduct
variable {K : DGAlgebra.Complex R} (P : GradedProduct K)

def multiplication : K ⊗ K ⟶ K where
  f q := mapBifunctorDesc (K₁:=K) (K₂:=K) (F:=curriedTensor (ModuleCat R))
    (c:=ComplexShape.up ℤ) (fun i j h => P.component i j q h)
  comm' p q hpq := by
    change p+1=q at hpq
    apply mapBifunctor.hom_ext (K₁:=K) (K₂:=K)
      (F:=curriedTensor (ModuleCat R)) (c:=ComplexShape.up ℤ)
    intro i j hij
    change i+j=p at hij
    subst p
    change ιTensorObj K K i j (i+j) rfl ≫
      (mapBifunctorDesc (fun i' j' h => P.component i' j' (i+j) h) ≫ K.d (i+j) q) = _
    rw [← Category.assoc,ι_mapBifunctorDesc,P.comm_d i j q hpq]
    change _ = ιTensorObj K K i j (i+j) rfl ≫
      ((K ⊗ K).d (i+j) q ≫ mapBifunctorDesc (fun i j h => P.component i j q h))
    rw [← Category.assoc,DGAlgebra.ιTensorObj_d K K i j (i+j) q rfl hpq,
      Preadditive.add_comp,Linear.units_smul_comp,Category.assoc,
      ι_mapBifunctorDesc,Category.assoc,ι_mapBifunctorDesc]

@[reassoc] theorem ι_multiplication (i j q : ℤ) (h : i+j=q) :
    ιTensorObj K K i j q h ≫ P.multiplication.f q=P.component i j q h := by
  change ιMapBifunctor K K (curriedTensor (ModuleCat R)) (ComplexShape.up ℤ) i j q h ≫
    mapBifunctorDesc (fun i j h => P.component i j q h)=_
  exact ι_mapBifunctorDesc _ i j h

theorem one_mul : P.unit ▷ K ≫ P.multiplication=(λ_ K).hom := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply (cancel_epi ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) p).map (λ_ K).inv)).1
  change (λ_ K).inv.f p ≫ ((P.unit ▷ K).f p ≫ P.multiplication.f p)=
    (λ_ K).inv.f p ≫ (λ_ K).hom.f p
  have hid : (λ_ K).inv.f p ≫ (λ_ K).hom.f p=𝟙 _ :=
    congrArg (fun f : K ⟶ K => f.f p) (λ_ K).inv_hom_id
  have hinv : (λ_ K).inv.f p=(λ_ (K.X p)).inv ≫
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ▷ K.X p) ≫
        ιTensorObj (𝟙_ (DGAlgebra.Complex R)) K 0 p p (zero_add p) :=
    HomologicalComplex.leftUnitor'_inv K p
  rw [hid,hinv]
  simp only [Category.assoc]
  rw [DGAlgebra.tensorRight_component_map_assoc,← comp_whiskerRight_assoc,ι_multiplication]
  exact P.left_unit p

theorem mul_one : K ◁ P.unit ≫ P.multiplication=(ρ_ K).hom := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply (cancel_epi ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) p).map (ρ_ K).inv)).1
  change (ρ_ K).inv.f p ≫ ((K ◁ P.unit).f p ≫ P.multiplication.f p)=
    (ρ_ K).inv.f p ≫ (ρ_ K).hom.f p
  have hid : (ρ_ K).inv.f p ≫ (ρ_ K).hom.f p=𝟙 _ :=
    congrArg (fun f : K ⟶ K => f.f p) (ρ_ K).inv_hom_id
  have hinv : (ρ_ K).inv.f p=(ρ_ (K.X p)).inv ≫
      (K.X p ◁ (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv) ≫
        ιTensorObj K (𝟙_ (DGAlgebra.Complex R)) p 0 p (add_zero p) :=
    HomologicalComplex.rightUnitor'_inv K p
  rw [hid,hinv]
  simp only [Category.assoc]
  rw [DGAlgebra.tensorLeft_component_map_assoc,← whiskerLeft_comp_assoc,ι_multiplication]
  exact P.right_unit p

theorem mul_assoc : P.multiplication ▷ K ≫ P.multiplication =
    (α_ K K K).hom ≫ K ◁ P.multiplication ≫ P.multiplication := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply mapBifunctor₁₂.hom_ext (F₁₂:=curriedTensor (ModuleCat R))
    (G:=curriedTensor (ModuleCat R)) (K₁:=K) (K₂:=K) (K₃:=K)
    (c₁₂:=ComplexShape.up ℤ) (c₄:=ComplexShape.up ℤ)
  intro i j k h
  change i+j+k=q at h
  rw [mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ i j k (i+j) q rfl h]
  simp only [HomologicalComplex.comp_f,Category.assoc]
  change (ιTensorObj K K i j (i+j) rfl ▷ K.X k) ≫
    ιTensorObj (K ⊗ K) K (i+j) k q h ≫ (P.multiplication ▷ K).f q ≫ P.multiplication.f q =
    (ιTensorObj K K i j (i+j) rfl ▷ K.X k) ≫
    ιTensorObj (K ⊗ K) K (i+j) k q h ≫ (α_ K K K).hom.f q ≫
      (K ◁ P.multiplication).f q ≫ P.multiplication.f q
  rw [DGAlgebra.tensorRight_component_map_assoc,← comp_whiskerRight_assoc,
    ι_multiplication,DGAlgebra.ιTensorObj_associator_hom_assoc,
    DGAlgebra.tensorLeft_component_map_assoc,← whiskerLeft_comp_assoc,
    ι_multiplication,ι_multiplication]
  rw [ι_multiplication]
  exact P.assoc i j k q h

def toAlgebra : DGAlgebra.Algebra R where
  X := K
  mon := {one:=P.unit,mul:=P.multiplication,one_mul:=P.one_mul,mul_one:=P.mul_one,mul_assoc:=P.mul_assoc}

end GradedProduct
end
end MaoLuExt

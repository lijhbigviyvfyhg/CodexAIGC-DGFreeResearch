import MaoLuDual.RegularVector

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

@[simp] theorem mulElem_zero_left (E : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (b : E.X.X j) : mulElem E i j q h 0 b=0 := by
  exact (congrArg ((multiplication E).f q) (tmul_zero_left E.X E.X i j q h b)).trans (map_zero _)

@[simp] theorem mulElem_zero_right (E : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a : E.X.X i) : mulElem E i j q h a 0=0 := by
  exact (congrArg ((multiplication E).f q) (tmul_zero_right E.X E.X i j q h a)).trans (map_zero _)

@[simp] theorem regularVectorModule_actionComponent (E : DGAlgebra.Algebra R) (n : ℕ)
    (i j q : ℤ) (h : i+j=q) :
    actionComponent (regularVectorModule E n) i j q h=regularVectorAction E n i j q h :=
  GradedAction.actionComponent_toModule _ i j q h

def regularVectorEvalChain (E : DGAlgebra.Algebra R) (n : ℕ) (t : Fin n) :
    (regularVectorComplex E n) ⟶ E.X where
  f q := ModuleCat.ofHom (LinearMap.proj t)
  comm' _ _ _ := rfl

def regularVectorEval (E : DGAlgebra.Algebra R) (n : ℕ) (t : Fin n) :
    regularVectorModule E n ⟶ regularModule E := by
  letI : Mod_Class E.X (regularVectorComplex E n) := (regularVectorModule E n).mod
  letI : Mod_Class E.X E.X := (regularModule E).mod
  have hm : IsMod_Hom E.X (regularVectorEvalChain E n t) :=
    (isModHom_iff_actionComponent (M:=regularVectorModule E n) (N:=regularModule E)
      (regularVectorEvalChain E n t)).2 (by
      intro i j q h
      rw [regularVectorModule_actionComponent]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro a v
      rfl)
  exact Mod_.Hom.mk' (regularVectorEvalChain E n t) hm.smul_hom

def regularVectorInjChain (E : DGAlgebra.Algebra R) (n : ℕ) (t : Fin n) :
    E.X ⟶ regularVectorComplex E n where
  f q := ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n => E.X.X q) t)
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext s
    change E.X.d p q ((Pi.single t a : Fin n → E.X.X p) s)=
      (Pi.single t (E.X.d p q a) : Fin n → E.X.X q) s
    by_cases hs : s=t
    · subst s; rw [Pi.single_eq_same,Pi.single_eq_same]
    ·
      rw [Pi.single_eq_of_ne hs,Pi.single_eq_of_ne hs,map_zero]

def regularVectorInj (E : DGAlgebra.Algebra R) (n : ℕ) (t : Fin n) :
    regularModule E ⟶ regularVectorModule E n := by
  letI : Mod_Class E.X (regularVectorComplex E n) := (regularVectorModule E n).mod
  letI : Mod_Class E.X E.X := (regularModule E).mod
  have hm : IsMod_Hom E.X (regularVectorInjChain E n t) :=
    (isModHom_iff_actionComponent (M:=regularModule E) (N:=regularVectorModule E n)
      (regularVectorInjChain E n t)).2 (by
      intro i j q h
      rw [regularVectorModule_actionComponent]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro a b
      funext s
      change (Pi.single t (mulElem E i j q h a b) : Fin n → E.X.X q) s=
        mulElem E i j q h a ((Pi.single t b : Fin n → E.X.X j) s)
      by_cases hs : s=t
      · subst s; rw [Pi.single_eq_same,Pi.single_eq_same]
      ·
        rw [Pi.single_eq_of_ne hs,Pi.single_eq_of_ne hs,mulElem_zero_right])
  exact Mod_.Hom.mk' (regularVectorInjChain E n t) hm.smul_hom

@[simp] theorem regularVectorInj_eval (E : DGAlgebra.Algebra R) (n : ℕ) (s t : Fin n) :
    regularVectorInj E n s ≫ regularVectorEval E n t =
      if t=s then 𝟙 (regularModule E) else 0 := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  by_cases h : t=s
  · subst t
    rw [if_pos rfl]
    change (Pi.single s a : Fin n → E.X.X q) s=a
    rw [Pi.single_eq_same]
  · simp only [if_neg h]
    change (Pi.single s a : Fin n → E.X.X q) t=0
    rw [Pi.single_eq_of_ne h]

theorem regularVector_sum_eval_inj (E : DGAlgebra.Algebra R) (n : ℕ) :
    ∑ t : Fin n, regularVectorEval E n t ≫ regularVectorInj E n t=𝟙 (regularVectorModule E n) := by
  apply Mod_.hom_ext
  change (forgetModule E).map (∑ t : Fin n, regularVectorEval E n t ≫ regularVectorInj E n t)=_
  rw [Functor.map_sum]
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have hs : ∀ (s : Finset (Fin n)),
      (∑ t ∈ s, (forgetModule E).map (regularVectorEval E n t ≫ regularVectorInj E n t)).f q v =
        ∑ t ∈ s, (Pi.single t (v t) : Fin n → E.X.X q) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert t s ht ih =>
      simp only [Finset.sum_insert ht]
      change (Pi.single t (v t) : Fin n → E.X.X q)+
        (show Fin n → E.X.X q from
          (∑ t ∈ s, (forgetModule E).map (regularVectorEval E n t ≫ regularVectorInj E n t)).f q v)=_
      rw [ih]
  rw [hs Finset.univ]
  exact Finset.univ_sum_single v

end
end MaoLuDual

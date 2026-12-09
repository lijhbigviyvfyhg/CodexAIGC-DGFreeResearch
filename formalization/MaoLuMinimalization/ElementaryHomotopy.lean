import MaoLuMinimalization.ImageComplex

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {S : Type} [CommRing S]
variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ) (t : K.X (p+1)⟶K.X p)

def elementaryHom (i j : ℤ) : K.X i⟶K.X j :=
  if hi : i=p+1 then if hj : j=p then
    eqToHom (congrArg K.X hi) ≫ t ≫ eqToHom (congrArg K.X hj.symm)
  else 0 else 0

theorem elementaryHom_zero (i j : ℤ) (hij : ¬(ComplexShape.up ℤ).Rel j i) : elementaryHom K p t i j=0 := by
  unfold elementaryHom
  split_ifs with hi hj
  · exact False.elim (hij (by change j+1=i; omega))
  · rfl
  · rfl

def elementaryBoundary : K⟶K := Homotopy.nullHomotopicMap (elementaryHom K p t)

def elementaryNullHomotopy : Homotopy (elementaryBoundary K p t) 0 :=
  Homotopy.nullHomotopy (elementaryHom K p t) (elementaryHom_zero K p t)

theorem elementaryBoundary_low : (elementaryBoundary K p t).f p=K.d p (p+1) ≫ t := by
  rw [elementaryBoundary,Homotopy.nullHomotopicMap_f (show (ComplexShape.up ℤ).Rel (p-1) p by change p-1+1=p; omega)
    (show (ComplexShape.up ℤ).Rel p (p+1) by rfl)]
  simp [elementaryHom,show p≠p+1 by omega]

theorem elementaryBoundary_high : (elementaryBoundary K p t).f (p+1)=t ≫ K.d p (p+1) := by
  rw [elementaryBoundary,Homotopy.nullHomotopicMap_f (show (ComplexShape.up ℤ).Rel p (p+1) by rfl)
    (show (ComplexShape.up ℤ).Rel (p+1) (p+2) by change (p+1)+1=p+2; omega)]
  simp [elementaryHom,show p+2≠p+1 by omega]

theorem elementaryBoundary_off (i : ℤ) (hi : i≠p) (hi' : i≠p+1) : (elementaryBoundary K p t).f i=0 := by
  rw [elementaryBoundary,Homotopy.nullHomotopicMap_f (show (ComplexShape.up ℤ).Rel (i-1) i by change i-1+1=i; omega)
    (show (ComplexShape.up ℤ).Rel i (i+1) by rfl)]
  simp [elementaryHom,hi,hi']

def elementaryProjection : K⟶K := 𝟙 K-elementaryBoundary K p t

def elementaryProjectionHomotopy : Homotopy (elementaryProjection K p t) (𝟙 K) := by
  have h := (Homotopy.refl (𝟙 K)).add ((elementaryNullHomotopy K p t).smul (-1:ℤ))
  simpa [elementaryProjection,sub_eq_add_neg] using h

theorem elementaryBoundary_idempotent (ht : t ≫ K.d p (p+1) ≫ t=t) :
    elementaryBoundary K p t ≫ elementaryBoundary K p t=elementaryBoundary K p t := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [HomologicalComplex.comp_f]
  by_cases hi : i=p
  · subst i
    rw [elementaryBoundary_low]
    simpa only [Category.assoc,ht]
  · by_cases hi' : i=p+1
    · subst i
      rw [elementaryBoundary_high]
      calc
        (t ≫ K.d p (p+1)) ≫ (t ≫ K.d p (p+1))=
            (t ≫ K.d p (p+1) ≫ t) ≫ K.d p (p+1) := by simp only [Category.assoc]
        _=t ≫ K.d p (p+1) := congrArg (fun f => f ≫ K.d p (p+1)) ht
    · simp only [elementaryBoundary_off K p t i hi hi',zero_comp]

theorem elementaryProjection_idempotent (ht : t ≫ K.d p (p+1) ≫ t=t) :
    elementaryProjection K p t ≫ elementaryProjection K p t=elementaryProjection K p t := by
  unfold elementaryProjection
  simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,
    elementaryBoundary_idempotent K p t ht]
  abel

def elementaryCancellation (ht : t ≫ K.d p (p+1) ≫ t=t) :
    HomotopyEquiv K (imageComplex K (elementaryProjection K p t)) :=
  imageHomotopyEquiv K (elementaryProjection K p t) (elementaryProjection_idempotent K p t ht)
    (elementaryProjectionHomotopy K p t)

end
end MaoLuMinimalization

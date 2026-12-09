import MaoLuKoszulFunctors.RestrictionIsoModels
import MaoLuScalarSupport.ModuleRestrictionCochain

namespace MaoLuKoszulFunctors
open CategoryTheory HomologicalComplex DGAlgebra CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem isALinear_restrictionIso_iff (e : A ≅ B) (P Q : LeftModule B)
    {r : ℤ} (f : Cochain P.X Q.X r) :
    IsALinear (M := (restrictScalars e.hom).obj P)
      (N := (restrictScalars e.hom).obj Q) f ↔ IsALinear (M := P) (N := Q) f := by
  constructor
  · intro hf i t hit b
    have he : e.hom.hom.f i (e.inv.hom.f i b) = b :=
      congrArg (fun z : B.X ⟶ B.X => z.f i b) (congrArg Mon_.Hom.hom e.inv_hom_id)
    have h := hf i t hit (e.inv.hom.f i b)
    rw [restrictScalars_actionCochain,restrictScalars_actionCochain,he] at h
    exact h
  · exact fun hf => hf.restrictScalars e.hom

theorem restrictionHom_bijective (e : A ≅ B) (P Q : LeftModule B) (r : ℤ) :
    Function.Bijective (restrictScalarsCochainLinearMap e.hom P Q r) := by
  constructor
  · intro f g h
    have hv : f.val = g.val := congrArg
      (fun z : aLinearCochains ((restrictScalars e.hom).obj P)
        ((restrictScalars e.hom).obj Q) r => z.val) h
    exact Subtype.ext hv
  · intro f
    exact ⟨⟨f.val,(isALinear_restrictionIso_iff e P Q f.val).1 f.property⟩,rfl⟩

def restrictionHomIso (e : A ≅ B) (P Q : LeftModule B) :
    moduleHomComplex P Q ≅
      moduleHomComplex ((restrictScalars e.hom).obj P) ((restrictScalars e.hom).obj Q) := by
  letI (r : ℤ) : IsIso ((restrictScalarsHomComplex e.hom P Q).f r) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (restrictionHom_bijective e P Q r)
  letI := HomologicalComplex.Hom.isIso_of_components (restrictScalarsHomComplex e.hom P Q)
  exact asIso (restrictScalarsHomComplex e.hom P Q)

end
end MaoLuKoszulFunctors

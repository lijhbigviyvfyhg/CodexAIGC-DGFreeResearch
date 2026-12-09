import MaoLuDerivedTensor.BimoduleTensor

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem projective_moduleBiprod (P Q : LeftModule A) (hP : IsKProjective P) (hQ : IsKProjective Q) :
    IsKProjective (moduleBiprod P Q) := by
  apply (isKProjective_iff _).2
  rintro ⟨N⟩ hN
  apply subsingleton_of_forall_eq 0
  intro f
  have h₀ : (toModuleHomotopy A).map (moduleBiprodInl P Q) ≫ f=0 :=
    ((isKProjective_iff P).1 hP ((toModuleHomotopy A).obj N) hN).elim _ _
  have h₁ : (toModuleHomotopy A).map (moduleBiprodInr P Q) ≫ f=0 :=
    ((isKProjective_iff Q).1 hQ ((toModuleHomotopy A).obj N) hN).elim _ _
  have he : (toModuleHomotopy A).map (moduleBiprodFst P Q) ≫
        (toModuleHomotopy A).map (moduleBiprodInl P Q)+
      (toModuleHomotopy A).map (moduleBiprodSnd P Q) ≫
        (toModuleHomotopy A).map (moduleBiprodInr P Q)=𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_add,moduleBiprod_total,CategoryTheory.Functor.map_id]
  calc
    f = 𝟙 _ ≫ f := (Category.id_comp f).symm
    _ = _ := by rw [← he,Preadditive.add_comp,Category.assoc,Category.assoc,h₀,h₁,comp_zero,comp_zero,add_zero]

theorem projective_moduleCylinder (P : LeftModule A) (hP : IsKProjective P) :
    IsKProjective (moduleCylinder P) :=
  isKProjective_cone (moduleCylinderDiagonal P) hP (projective_moduleBiprod P P hP hP)

variable {k : Type u} [Field k]

theorem fromEnveloping_kFlat (A B : DGAlgebra.Algebra k)
    (P : LeftModule (MaoLuBimod.enveloping A B)) (hP : IsKProjective P) :
    IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P) :=
  bimodule_projective_kFlat _ (isKProjective_of_moduleIso (MaoLuBimod.toFromIso P).symm hP)

end
end MaoLuDerivedTensor

import MaoLuTwistFaithful.ElementActions

namespace MaoLuTwistFaithful
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod
noncomputable section
universe u
variable {R : Type u} [CommRing R] (A B : DGAlgebra.Algebra R)

def cohomologyIsoOfDerivedIso (n : ℤ) {M N : Bimod A B}
    (e : (toDerivedBimodule A B).obj M ≅ (toDerivedBimodule A B).obj N) :
    (bimoduleCohomology A B n).obj M ≅ (bimoduleCohomology A B n).obj N :=
  (derivedBimoduleCohomologyFactors A B n).symm.app M ≪≫
    (derivedBimoduleCohomology A B n).mapIso e ≪≫
    (derivedBimoduleCohomologyFactors A B n).app N

theorem cohomologyIso_intertwines (n : ℤ)
    (τ : bimoduleCohomology A B n ⟶ bimoduleCohomology A B n) {M N : Bimod A B}
    (e : (toDerivedBimodule A B).obj M ≅ (toDerivedBimodule A B).obj N) :
    τ.app M ≫ (cohomologyIsoOfDerivedIso A B n e).hom =
      (cohomologyIsoOfDerivedIso A B n e).hom ≫ τ.app N := by
  let η := derivedBimoduleCohomologyFactors A B n
  let σ : toDerivedBimodule A B ⋙ derivedBimoduleCohomology A B n ⟶
      toDerivedBimodule A B ⋙ derivedBimoduleCohomology A B n := η.hom ≫ τ ≫ η.inv
  let σ' := Localization.Construction.natTransExtension σ
  have he (P : Bimod A B) : σ'.app ((toDerivedBimodule A B).obj P)=
      η.hom.app P ≫ τ.app P ≫ η.inv.app P :=
    Localization.Construction.NatTransExtension.app_eq σ P
  have hn := σ'.naturality e.hom
  rw [he M,he N] at hn
  apply (cancel_epi (η.hom.app M)).1
  apply (cancel_mono (η.inv.app N)).1
  dsimp only [η] at hn ⊢
  simpa only [cohomologyIsoOfDerivedIso,Iso.trans_hom,Iso.app_hom,Iso.symm_hom,
    Functor.mapIso_hom,Category.assoc,Iso.hom_inv_id_app_assoc,Iso.hom_inv_id_app,
    Iso.inv_hom_id_app_assoc,Iso.inv_hom_id_app,Category.comp_id,Category.id_comp] using hn.symm

def leftCohomologyAction (n : ℤ) (a : 𝟙_ (Complex R) ⟶ A.X) :
    bimoduleCohomology A B n ⟶ bimoduleCohomology A B n :=
  Functor.whiskerRight (leftElementAction A B a)
    (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n)

def rightCohomologyAction (n : ℤ) (b : 𝟙_ (Complex R) ⟶ B.X) :
    bimoduleCohomology A B n ⟶ bimoduleCohomology A B n :=
  Functor.whiskerRight (rightElementAction A B b)
    (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n)

end
end MaoLuTwistFaithful

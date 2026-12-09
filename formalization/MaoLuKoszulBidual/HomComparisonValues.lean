import MaoLuKoszulFunctors.RestrictionHomIso
import MaoLuDual.HomRightFunctor

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem restrictionHomIso_hom_val (e : A ≅ B) (P Q : LeftModule B)
    (r : ℤ) (f : aLinearCochains P Q r) :
    ((restrictionHomIso e P Q).hom.f r f).val = f.val := rfl

theorem leftRightPostcomp_val (Q : LeftModule (opposite B)) (P : LeftModule (opposite B))
    (r : ℤ) (f : aLinearCochains P Q r) :
    ((moduleHomPostcomp P (leftRightIso Q).inv).f r f).val = f.val := by
  change f.val.comp (Cochain.ofHom (𝟙 Q.X)) (add_zero r) = f.val
  exact Cochain.comp_id _

theorem leftRightPrecomp_val (P Q : LeftModule (opposite B))
    (r : ℤ) (f : aLinearCochains P Q r) :
    ((moduleHomPrecomp (leftRightIso P).hom Q).f r f).val = f.val := by
  change (Cochain.ofHom (𝟙 P.X)).comp f.val (zero_add r) = f.val
  exact Cochain.id_comp _

def moduleHomConjugateIso {P Q : LeftModule A} (e : P ≅ Q) :
    moduleHomComplex P P ≅ moduleHomComplex Q Q :=
  (moduleHomCovariant P).mapIso e ≪≫
    ((Functor.flip (moduleHomFunctor A)).obj Q).mapIso e.symm.op

theorem leftRightEndConjugate_val (P : LeftModule (opposite B))
    (r : ℤ) (f : aLinearCochains P P r) :
    ((moduleHomConjugateIso (leftRightIso P).symm).hom.f r f).val = f.val := by
  exact (leftRightPrecomp_val P (rightAsLeft (leftAsRight P)) r
    ((moduleHomPostcomp P (leftRightIso P).inv).f r f)).trans
      (leftRightPostcomp_val P P r f)

end
end MaoLuKoszulBidual

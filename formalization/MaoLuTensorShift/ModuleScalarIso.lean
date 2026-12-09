import MaoLuTensorShift.RelativeShiftNatural

namespace MaoLuTensorShift
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual
open MaoLuConstantModules MaoLuCentralBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def moduleIsoOfScalar {M N : LeftModule (constantAlgebra (R := R) S)} (e : M.X≅N.X)
    (hs : ∀ s : S, (scalarEnd M s).hom≫e.hom=e.hom≫(scalarEnd N s).hom) : M≅N := by
  letI : IsMod_Hom (constantAlgebra (R := R) S).X e.hom :=
    (isModHom_iff_actionComponent (M := M) (N := N) e.hom).2 (by
      intro i j q h
      apply ModuleCat.hom_ext
      apply TensorProduct.ext
      apply LinearMap.ext
      intro a
      apply LinearMap.ext
      intro m
      by_cases hi : i=0
      · subst i
        have hq : q=j := by omega
        cases hq
        have he := congrArg (fun f => f.f j m) (hs a.val)
        change e.hom.f j (scalarLinear M j a.val m)=scalarLinear N j a.val (e.hom.f j m) at he
        change e.hom.f j (actionComponent M 0 j j (zero_add j) (a ⊗ₜ[R] m))=
          actionComponent N 0 j j (zero_add j) (a ⊗ₜ[R] e.hom.f j m)
        exact he
      · have ha : a=0 := zeroPiece_eq_zero S i hi a
        subst a
        simp)
  exact InternalModule.isoOfUnderlyingIso (M := M) (N := N) e

end
end MaoLuTensorShift

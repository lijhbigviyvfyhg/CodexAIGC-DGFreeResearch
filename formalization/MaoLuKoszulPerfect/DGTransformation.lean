import MaoLuTensorSupport.ModuleDGFunctorTriangle

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

structure DGTransformation (F G : ModuleDGFunctor A) where
  toNatTrans : F.toFunctor ⟶ G.toFunctor
  homogeneous {N N' : LeftModule A} {k : ℤ} (f : aLinearCochains N N' k) :
    (Cochain.ofHom (toNatTrans.app N)).comp (G.map f) (zero_add k) =
      (F.map f).comp (Cochain.ofHom (toNatTrans.app N')) (add_zero k)

namespace DGTransformation
variable {F G : ModuleDGFunctor A} (T : DGTransformation F G)

theorem shift_naturality (N : LeftModule A) (n : ℤ) :
    T.toNatTrans.app (shiftModule N n) ≫ G.shiftHom N n =
      F.shiftHom N n ≫ (CategoryTheory.shiftFunctor (Complex.{u,u} R) n).map (T.toNatTrans.app N) := by
  have hs := T.homogeneous (moduleTranslationInv N n)
  apply HomologicalComplex.Hom.ext
  funext p
  have hv := Cochain.congr_v hs p (p+n) rfl
  rw [Cochain.zero_cochain_comp_v,Cochain.comp_zero_cochain_v,Cochain.ofHom_v,Cochain.ofHom_v] at hv
  change (T.toNatTrans.app (shiftModule N n)).f p ≫ (G.shiftHom N n).f p =
    (F.shiftHom N n).f p ≫ (T.toNatTrans.app N).f (p+n)
  rw [F.shiftHom_f,G.shiftHom_f]
  exact hv

theorem commShift :
    letI := F.commShift
    letI := G.commShift
    NatTrans.CommShift T.toNatTrans ℤ := by
  letI := F.commShift
  letI := G.commShift
  constructor
  intro n
  apply NatTrans.ext
  funext N
  change F.shiftHom N n ≫ (CategoryTheory.shiftFunctor (Complex.{u,u} R) n).map (T.toNatTrans.app N) =
    T.toNatTrans.app (shiftModule N n) ≫ G.shiftHom N n
  exact (T.shift_naturality N n).symm

set_option maxHeartbeats 1200000 in
theorem signedCommShift :
    letI := F.signedCommShift
    letI := G.signedCommShift
    NatTrans.CommShift T.toNatTrans ℤ := by
  letI := F.signedCommShift
  letI := G.signedCommShift
  constructor
  intro n
  apply NatTrans.ext
  funext N
  change ((n.negOnePow • (F.shiftNatIso n).hom).app N) ≫
      (CategoryTheory.shiftFunctor (Complex.{u,u} R) n).map (T.toNatTrans.app N) =
    T.toNatTrans.app (shiftModule N n) ≫ ((n.negOnePow • (G.shiftNatIso n).hom).app N)
  rw [NatTrans.app_units_zsmul,NatTrans.app_units_zsmul]
  change (n.negOnePow • F.shiftHom N n) ≫
      (CategoryTheory.shiftFunctor (Complex.{u,u} R) n).map (T.toNatTrans.app N) =
    T.toNatTrans.app (shiftModule N n) ≫ (n.negOnePow • G.shiftHom N n)
  rw [Linear.units_smul_comp,Linear.comp_units_smul]
  exact congrArg (fun f => n.negOnePow • f) (T.shift_naturality N n).symm

end DGTransformation
end
end MaoLuKoszulPerfect

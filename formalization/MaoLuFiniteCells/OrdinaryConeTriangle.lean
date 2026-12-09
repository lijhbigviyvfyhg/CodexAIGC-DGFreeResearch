import MaoLuFiniteCells.OrdinaryConeChain
import MaoLuDGSupport.ModuleHomConeTriangle

namespace MaoLuFiniteCells
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuExactModels
open CategoryTheory.Pretriangulated
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {M N : LeftModule (constantAlgebra (R := R) S)}

theorem signedOrdinary_shift_one (M : LeftModule (constantAlgebra (R := R) S)) :
    ((signedOrdinary (R := R) (S := S)).commShiftIso (1 : ℤ)).hom.app M=
      -(ordinaryShiftIso M 1).hom := by
  change (signIso (1 : ℤ) (ordinaryShiftNatIso 1)).hom.app M=_
  simp only [signIso,NatTrans.app_units_zsmul,Int.negOnePow_one,Units.neg_smul,one_smul]
  rfl

theorem ordinaryCone_inr (f : M⟶N) :
    ordinaryMap (moduleConeInr f)≫(ordinaryConeIso f).hom=CochainComplex.mappingCone.inr (ordinaryMap f) := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply homotopyCofiber.ext_to_X (ordinaryMap f) p (p+1) rfl
  · rw [HomologicalComplex.comp_f,Category.assoc]
    change (ordinaryMap (moduleConeInr f)).f p≫ordinaryConeComponentHom f p≫
      homotopyCofiber.fstX (ordinaryMap f) p (p+1) rfl=_
    rw [ordinaryConeComponentHom_fst]
    erw [homotopyCofiber.inrX_fstX (ordinaryMap f) p (p+1) rfl]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun z => z x) (homotopyCofiber.inrX_fstX f.hom p (p+1) rfl)
  · rw [HomologicalComplex.comp_f,Category.assoc]
    change (ordinaryMap (moduleConeInr f)).f p≫ordinaryConeComponentHom f p≫
      homotopyCofiber.sndX (ordinaryMap f) p=_
    rw [ordinaryConeComponentHom_snd]
    erw [homotopyCofiber.inrX_sndX (ordinaryMap f) p]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun z => z x) (homotopyCofiber.inrX_sndX f.hom p)

theorem ordinaryCone_proj (f : M⟶N) :
    (ordinaryConeIso f).hom≫(CochainComplex.mappingCone.triangle (ordinaryMap f)).mor₃=
      signedOrdinary.map (moduleConeProj f)≫((signedOrdinary (R := R) (S := S)).commShiftIso (1 : ℤ)).hom.app M := by
  rw [signedOrdinary_shift_one]
  apply HomologicalComplex.Hom.ext
  funext p
  rw [HomologicalComplex.comp_f,complexConeTriangle_mor3_f]
  change ordinaryConeComponentHom f p≫(-homotopyCofiber.fstX (ordinaryMap f) p (p+1) rfl)=
    (ordinaryMap (moduleConeProj f)).f p≫(-(ordinaryShiftIso M 1).hom.f p)
  rw [Preadditive.comp_neg,ordinaryConeComponentHom_fst,Preadditive.comp_neg]
  rfl

def signedOrdinaryTriangleIso (f : M⟶N) :
    (signedOrdinary (R := R) (S := S)).mapTriangle.obj (moduleStandardTriangle f)≅
      CochainComplex.mappingCone.triangle (ordinaryMap f) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (ordinaryConeIso f)
    (by simp only [Functor.mapTriangle,moduleStandardTriangle,Category.comp_id,Category.id_comp]; rfl)
    (by simpa only [Category.id_comp] using ordinaryCone_inr f)
    (by simpa only [Functor.map_id,Category.comp_id] using (ordinaryCone_proj f).symm)

end
end MaoLuFiniteCells

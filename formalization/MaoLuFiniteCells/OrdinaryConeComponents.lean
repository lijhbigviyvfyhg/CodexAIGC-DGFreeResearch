import MaoLuFiniteCells.SignedOrdinaryInput

namespace MaoLuFiniteCells
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuExactModels
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {M N : LeftModule (constantAlgebra (R := R) S)}

def ordinaryConeFst (f : M⟶N) (p : ℤ) :
    (ordinaryComplex (moduleCone f)).X p⟶(ordinaryComplex M).X (p+1) :=
  (ordinaryMap (moduleConeProj f)).f p≫(ordinaryShiftIso M 1).hom.f p

theorem ordinaryConeFst_apply (f : M⟶N) (p : ℤ) (x : (moduleCone f).X.X p) :
    ordinaryConeFst f p x=homotopyCofiber.fstX f.hom p (p+1) rfl x := rfl

theorem ordinaryConeSnd_smul (f : M⟶N) (p : ℤ) (s : S) (x : (moduleCone f).X.X p) :
    homotopyCofiber.sndX f.hom p (scalarLinear (moduleCone f) p s x)=
      scalarLinear N p s (homotopyCofiber.sndX f.hom p x) := by
  have h := congrArg (fun z => z (scalarElement (R := R) s ⊗ₜ[R] x))
    (coneActionComponent_snd f 0 p p (zero_add p))
  change homotopyCofiber.sndX f.hom p
    (coneActionComponent f 0 p p (zero_add p) (scalarElement s ⊗ₜ[R] x))=_ at h
  rw [scalarLinear_apply,moduleCone_actionComponent]
  exact h

def ordinaryConeSnd (f : M⟶N) (p : ℤ) :
    (ordinaryComplex (moduleCone f)).X p⟶(ordinaryComplex N).X p :=
  ModuleCat.ofHom (X := (ordinaryComplex (moduleCone f)).X p) (Y := (ordinaryComplex N).X p) {
    toFun := homotopyCofiber.sndX f.hom p
    map_add' := (homotopyCofiber.sndX f.hom p).hom.map_add
    map_smul' := ordinaryConeSnd_smul f p }

def ordinaryConeComponentHom (f : M⟶N) (p : ℤ) :
    (ordinaryComplex (moduleCone f)).X p⟶(CochainComplex.mappingCone (ordinaryMap f)).X p :=
  ordinaryConeFst f p≫homotopyCofiber.inlX (ordinaryMap f) (p+1) p rfl+
    ordinaryConeSnd f p≫homotopyCofiber.inrX (ordinaryMap f) p

@[reassoc] theorem ordinaryConeComponentHom_fst (f : M⟶N) (p : ℤ) :
    ordinaryConeComponentHom f p≫homotopyCofiber.fstX (ordinaryMap f) p (p+1) rfl=
      ordinaryConeFst f p := by
  simp [ordinaryConeComponentHom,Category.assoc]

@[reassoc] theorem ordinaryConeComponentHom_snd (f : M⟶N) (p : ℤ) :
    ordinaryConeComponentHom f p≫homotopyCofiber.sndX (ordinaryMap f) p=
      ordinaryConeSnd f p := by
  simp [ordinaryConeComponentHom,Category.assoc]

end
end MaoLuFiniteCells

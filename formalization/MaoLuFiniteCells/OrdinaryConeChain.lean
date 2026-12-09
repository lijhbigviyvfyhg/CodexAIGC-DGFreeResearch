import MaoLuFiniteCells.OrdinaryConeIso

namespace MaoLuFiniteCells
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuExactModels
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {M N : LeftModule (constantAlgebra (R := R) S)}

theorem ordinaryConeComponent_comm (f : M⟶N) (p : ℤ) :
    ordinaryConeComponentHom f p≫(CochainComplex.mappingCone (ordinaryMap f)).d p (p+1)=
      (ordinaryComplex (moduleCone f)).d p (p+1)≫ordinaryConeComponentHom f (p+1) := by
  apply homotopyCofiber.ext_to_X (ordinaryMap f) (p+1) (p+1+1) rfl
  · rw [Category.assoc]
    erw [homotopyCofiber.d_fstX (ordinaryMap f) p (p+1) (p+1+1) rfl rfl]
    simp only [Preadditive.comp_neg,←Category.assoc,ordinaryConeComponentHom_fst]
    rw [Category.assoc ((ordinaryComplex (moduleCone f)).d p (p+1))
      (ordinaryConeComponentHom f (p+1)) _,ordinaryConeComponentHom_fst]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change -M.X.d (p+1) (p+1+1) (homotopyCofiber.fstX f.hom p (p+1) rfl x)=
      homotopyCofiber.fstX f.hom (p+1) (p+1+1) rfl ((moduleCone f).X.d p (p+1) x)
    exact (congrArg (fun z => z x) (cone_d_fst f p (p+1) rfl)).symm
  · rw [Category.assoc]
    erw [homotopyCofiber.d_sndX (ordinaryMap f) p (p+1) rfl]
    simp only [Preadditive.comp_add,←Category.assoc,ordinaryConeComponentHom_fst,
      ordinaryConeComponentHom_snd]
    rw [Category.assoc ((ordinaryComplex (moduleCone f)).d p (p+1))
      (ordinaryConeComponentHom f (p+1)) _,ordinaryConeComponentHom_snd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f.hom.f (p+1) (homotopyCofiber.fstX f.hom p (p+1) rfl x)+
      N.X.d p (p+1) (homotopyCofiber.sndX f.hom p x)=
        homotopyCofiber.sndX f.hom (p+1) ((moduleCone f).X.d p (p+1) x)
    exact (congrArg (fun z => z x) (cone_d_snd f p (p+1) rfl)).symm

def ordinaryConeIso (f : M⟶N) :
    ordinaryComplex (moduleCone f)≅CochainComplex.mappingCone (ordinaryMap f) :=
  HomologicalComplex.Hom.isoOfComponents (ordinaryConeComponentIso f) (by
    rintro p _ rfl
    exact ordinaryConeComponent_comm f p)

end
end MaoLuFiniteCells

import MaoLuFiniteCells.OrdinaryConeComponents
import MaoLuFiniteCells.ConeElements

namespace MaoLuFiniteCells
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuExactModels
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {M N : LeftModule (constantAlgebra (R := R) S)}

theorem ordinaryConeComponent_fst_apply (f : M⟶N) (p : ℤ) (x : (moduleCone f).X.X p) :
    homotopyCofiber.fstX (ordinaryMap f) p (p+1) rfl (ordinaryConeComponentHom f p x)=
      homotopyCofiber.fstX f.hom p (p+1) rfl x :=
  congrArg (fun z => z x) (ordinaryConeComponentHom_fst f p)

theorem ordinaryConeComponent_snd_apply (f : M⟶N) (p : ℤ) (x : (moduleCone f).X.X p) :
    homotopyCofiber.sndX (ordinaryMap f) p (ordinaryConeComponentHom f p x)=
      homotopyCofiber.sndX f.hom p x :=
  congrArg (fun z => z x) (ordinaryConeComponentHom_snd f p)

theorem ordinaryConeComponent_bijective (f : M⟶N) (p : ℤ) :
    Function.Bijective (ordinaryConeComponentHom f p) := by
  constructor
  · intro x y hxy
    apply coneElement_ext f.hom p x y
    · have h := congrArg (homotopyCofiber.fstX (ordinaryMap f) p (p+1) rfl) hxy
      simpa only [ordinaryConeComponent_fst_apply] using h
    · have h := congrArg (homotopyCofiber.sndX (ordinaryMap f) p) hxy
      simpa only [ordinaryConeComponent_snd_apply] using h
  · intro y
    let a := homotopyCofiber.fstX (ordinaryMap f) p (p+1) rfl y
    let b := homotopyCofiber.sndX (ordinaryMap f) p y
    refine ⟨homotopyCofiber.inlX f.hom (p+1) p rfl a+homotopyCofiber.inrX f.hom p b,?_⟩
    apply coneElement_ext (ordinaryMap f) p
    · rw [ordinaryConeComponent_fst_apply,map_add]
      change (homotopyCofiber.inlX f.hom (p+1) p rfl≫homotopyCofiber.fstX f.hom p (p+1) rfl) a+
        (homotopyCofiber.inrX f.hom p≫homotopyCofiber.fstX f.hom p (p+1) rfl) b=_
      simp only [homotopyCofiber.inlX_fstX,homotopyCofiber.inrX_fstX,ModuleCat.id_apply]
      change a+0=a
      exact add_zero a
    · rw [ordinaryConeComponent_snd_apply,map_add]
      change (homotopyCofiber.inlX f.hom (p+1) p rfl≫homotopyCofiber.sndX f.hom p) a+
        (homotopyCofiber.inrX f.hom p≫homotopyCofiber.sndX f.hom p) b=_
      simp only [homotopyCofiber.inlX_sndX,homotopyCofiber.inrX_sndX,ModuleCat.id_apply]
      change 0+b=b
      exact zero_add b

def ordinaryConeComponentIso (f : M⟶N) (p : ℤ) :
    (ordinaryComplex (moduleCone f)).X p≅(CochainComplex.mappingCone (ordinaryMap f)).X p := by
  letI : IsIso (ordinaryConeComponentHom f p) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (ordinaryConeComponent_bijective f p)
  exact asIso (ordinaryConeComponentHom f p)

end
end MaoLuFiniteCells

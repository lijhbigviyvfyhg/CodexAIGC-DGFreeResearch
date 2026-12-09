import MaoLuFieldModels

namespace MaoLuFiniteCells
open CategoryTheory HomologicalComplex
noncomputable section
variable {T : Type} [CommRing T] {K L : CochainComplex (ModuleCat.{0} T) ℤ}

theorem coneElement_decomposition (f : K⟶L) (p : ℤ)
    (x : (CochainComplex.mappingCone f).X p) :
    homotopyCofiber.inlX f (p+1) p rfl (homotopyCofiber.fstX f p (p+1) rfl x)+
      homotopyCofiber.inrX f p (homotopyCofiber.sndX f p x)=x := by
  have h : homotopyCofiber.fstX f p (p+1) rfl≫homotopyCofiber.inlX f (p+1) p rfl+
      homotopyCofiber.sndX f p≫homotopyCofiber.inrX f p=𝟙 _ := by
    apply homotopyCofiber.ext_to_X f p (p+1) rfl
    · simp [Category.assoc]
    · simp [Category.assoc]
  exact congrArg (fun z => z x) h

theorem coneElement_ext (f : K⟶L) (p : ℤ) (x y : (CochainComplex.mappingCone f).X p)
    (hfst : homotopyCofiber.fstX f p (p+1) rfl x=homotopyCofiber.fstX f p (p+1) rfl y)
    (hsnd : homotopyCofiber.sndX f p x=homotopyCofiber.sndX f p y) : x=y := by
  rw [←coneElement_decomposition f p x,←coneElement_decomposition f p y,hfst,hsnd]

end
end MaoLuFiniteCells

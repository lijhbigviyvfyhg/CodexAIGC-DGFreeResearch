import DGAlgebra.ModuleTriangleShift

/-! The cone triangulation on the homotopy category of arbitrary DG modules. -/

universe u

open CategoryTheory CategoryTheory.Pretriangulated

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleDistinguished_invRotate {T : Triangle (ModuleHomotopyCategory A)}
    (hT : T ∈ moduleDistinguishedTriangles A) :
    T.invRotate ∈ moduleDistinguishedTriangles A :=
  moduleDistinguished_isomorphic
    (moduleDistinguished_shift (moduleDistinguished_rotate (moduleDistinguished_rotate hT)) (-1))
    ((invRotateIsoRotateRotateShiftFunctorNegOne _).app T)

theorem moduleDistinguished_rotate_iff (T : Triangle (ModuleHomotopyCategory A)) :
    T ∈ moduleDistinguishedTriangles A ↔ T.rotate ∈ moduleDistinguishedTriangles A := by
  constructor
  · exact moduleDistinguished_rotate
  · intro hT
    exact moduleDistinguished_isomorphic (moduleDistinguished_invRotate hT)
      ((triangleRotation _).unitIso.app T)

instance moduleHomotopyPretriangulated : Pretriangulated (ModuleHomotopyCategory A) where
  distinguishedTriangles := moduleDistinguishedTriangles A
  isomorphic_distinguished _ h _ e := moduleDistinguished_isomorphic h e
  contractible_distinguished := moduleContractible_distinguished
  distinguished_cocone_triangle := moduleDistinguished_cocone
  rotate_distinguished_triangle := moduleDistinguished_rotate_iff
  complete_distinguished_triangle_morphism := moduleDistinguished_complete_map

end DGAlgebra

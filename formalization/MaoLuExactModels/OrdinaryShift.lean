import MaoLuTiltingAction

namespace MaoLuExactModels
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem scalarLinear_shift (M : LeftModule (constantAlgebra (R := R) S))
    (n q : ℤ) (s : S) (m : M.X.X (q+n)) :
    scalarLinear (shiftModule M n) q s m=scalarLinear M (q+n) s m := by
  have h := congrArg (fun f => f.hom.f q m) (MaoLuCentralBimod.scalarEnd_shift M s n)
  dsimp only at h
  rw [moduleShiftFunctor_map_hom] at h
  exact h

def ordinaryShiftHom (M : LeftModule (constantAlgebra (R := R) S)) (n : ℤ) :
    ordinaryComplex (shiftModule M n) ⟶ (ordinaryComplex M)⟦n⟧ where
  f q := by
    letI := componentModule (shiftModule M n) q
    letI := componentModule M (q+n)
    exact ModuleCat.ofHom {
      toFun := fun x => x
      map_add' _ _ := rfl
      map_smul' s m := scalarLinear_shift M n q s m }
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl

def ordinaryShiftInv (M : LeftModule (constantAlgebra (R := R) S)) (n : ℤ) :
    (ordinaryComplex M)⟦n⟧ ⟶ ordinaryComplex (shiftModule M n) where
  f q := by
    letI := componentModule M (q+n)
    letI := componentModule (shiftModule M n) q
    exact ModuleCat.ofHom {
      toFun := fun x => x
      map_add' _ _ := rfl
      map_smul' s m := (scalarLinear_shift M n q s m).symm }
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl

def ordinaryShiftIso (M : LeftModule (constantAlgebra (R := R) S)) (n : ℤ) :
    ordinaryComplex (shiftModule M n) ≅ (ordinaryComplex M)⟦n⟧ where
  hom := ordinaryShiftHom M n
  inv := ordinaryShiftInv M n
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl

def ordinaryShiftNatIso (n : ℤ) :
    shiftFunctor (LeftModule (constantAlgebra (R := R) S)) n ⋙ toOrdinary ≅
      toOrdinary ⋙ shiftFunctor (CochainComplex (ModuleCat S) ℤ) n :=
  NatIso.ofComponents (fun M => ordinaryShiftIso M n) (by
    intro M N f
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change (((moduleShiftFunctor n).map f).hom.f q) m=f.hom.f (q+n) m
    rw [moduleShiftFunctor_map_hom]
    rfl)

end
end MaoLuExactModels

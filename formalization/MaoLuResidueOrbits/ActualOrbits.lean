import MaoLuResidueOrbits.ResidueTwo
import MaoLuResidueOrbits.CubicRigidImage
namespace MaoLuResidueOrbits
open CategoryTheory CategoryTheory.Limits DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual
open MaoLuFiniteCohomology MaoLuKoszulFunctors MaoLuKoszulGenerators MaoLuKoszulRestricted
open MaoLuDerivedObstruction MaoLuExactModels MaoLuFiniteHom MaoLuTiltingAction MaoLuTensorAction
noncomputable section
variable (k : Type) [Field k]

def finiteKoszulReflectIso1 (X Y : Derived (dgAlgebra (data1 k)))
    (hX : finiteCohomology (dgAlgebra (data1 k)) X)
    (hY : finiteCohomology (dgAlgebra (data1 k)) Y)
    (e : (koszulHomFunctor1 k).obj (Opposite.op X) ≅
      (koszulHomFunctor1 k).obj (Opposite.op Y)) : X ≅ Y := by
  let P := finiteCohomology (dgAlgebra (data1 k))
  let E := koszulFiniteCohomologyPerfectEquivalence1 k
  let X' : P.FullSubcategory := ⟨X,hX⟩
  let Y' : P.FullSubcategory := ⟨Y,hY⟩
  let v : E.functor.obj (Opposite.op X') ≅ E.functor.obj (Opposite.op Y') :=
    ObjectProperty.isoMk _ e
  exact P.ι.mapIso (E.functor.preimageIso v).symm.unop

/-- Nonzero rigid finite-cohomology objects with commutative actual endomorphisms
are actual integer shifts of the original residue module. -/
theorem originalRigidFiniteNormalForm1 (X : Derived (dgAlgebra (data1 k)))
    (hX : finiteCohomology (dgAlgebra (data1 k)) X) (hne : ¬ IsZero X)
    (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X) :
    ∃ n : ℤ, Nonempty (X ≅
      ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))⟦n⟧) := by
  let A := dgAlgebra (data1 k)
  let Z := (toDerived A).obj (trivialModule (data1 k))
  let E := constantAlgebra (R := k) (Truncated k 3)
  let F := koszulHomFunctor1 k
  obtain ⟨n,⟨e⟩⟩ := finiteKoszul1_normal_form k X hX hne hrig hcomm
  have hZ : finiteCohomology A (Z⟦-n⟧) :=
    (finiteCohomology A).le_shift (-n) Z (originalResidue_finiteCohomology (data1 k))
  let s : F.obj (Opposite.op (Z⟦-n⟧)) ≅ (F.obj (Opposite.op Z))⟦n⟧ := by
    simpa only [neg_neg] using contravariantShiftIso F Z (-n)
  let v : F.obj (Opposite.op (Z⟦-n⟧)) ≅
      ((toDerived E).obj (regularModule E))⟦n⟧ :=
    s ≪≫ (shiftFunctor (Derived E) n).mapIso (koszulHomResidueImage1 k)
  exact ⟨-n,⟨finiteKoszulReflectIso1 k X (Z⟦-n⟧) hX hZ (e ≪≫ v.symm)⟩⟩

/-- The given genuine DPic action is retained. Its residue image is not an
assumed hypothesis: exactness and the actual rigid normal form prove it. -/
theorem dpicOriginalResidueShift1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    ∃ n : ℤ, Nonempty (
      (dpicModuleEquivalence (dgAlgebra (data1 k)) x).functor.obj
        ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) ≅
      ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))⟦n⟧) := by
  let A := dgAlgebra (data1 k)
  let F := dpicModuleEquivalence A x
  let Z := (toDerived A).obj (trivialModule (data1 k))
  have hY : finiteCohomology A (F.functor.obj Z) :=
    (finiteCohomology_linearEquivalence_iff A A F Z).1
      (originalResidue_finiteCohomology (data1 k))
  have hne : ¬ IsZero (F.functor.obj Z) :=
    nonzero_map_equivalence F Z (originalResidue1_not_isZero k)
  have hcomm : CommutativeEnd (F.functor.obj Z) :=
    commutativeEnd_map_equivalence F Z (originalResidue1_commutativeEnd k)
  have hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (F.functor.obj Z ⟶ (F.functor.obj Z)⟦n⟧) := by
    intro n hn
    exact (equiv_subsingleton_iff (shiftedHomEquivOfAdditiveEquivalence F Z Z n)).1
      (originalResidue1_rigid k n hn)
  exact originalRigidFiniteNormalForm1 k (F.functor.obj Z) hY hne hrig hcomm


def finiteKoszulReflectIso2 (X Y : Derived (dgAlgebra (data2 k)))
    (hX : finiteCohomology (dgAlgebra (data2 k)) X)
    (hY : finiteCohomology (dgAlgebra (data2 k)) Y)
    (e : (koszulHomFunctor2 k).obj (Opposite.op X) ≅
      (koszulHomFunctor2 k).obj (Opposite.op Y)) : X ≅ Y := by
  let P := finiteCohomology (dgAlgebra (data2 k))
  let E := koszulFiniteCohomologyPerfectEquivalence2 k
  let X' : P.FullSubcategory := ⟨X,hX⟩
  let Y' : P.FullSubcategory := ⟨Y,hY⟩
  let v : E.functor.obj (Opposite.op X') ≅ E.functor.obj (Opposite.op Y') :=
    ObjectProperty.isoMk _ e
  exact P.ι.mapIso (E.functor.preimageIso v).symm.unop

/-- Nonzero rigid finite-cohomology objects with commutative actual endomorphisms
are actual integer shifts of the original residue module. -/
theorem originalRigidFiniteNormalForm2 (X : Derived (dgAlgebra (data2 k)))
    (hX : finiteCohomology (dgAlgebra (data2 k)) X) (hne : ¬ IsZero X)
    (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X) :
    ∃ n : ℤ, Nonempty (X ≅
      ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))⟦n⟧) := by
  let A := dgAlgebra (data2 k)
  let Z := (toDerived A).obj (trivialModule (data2 k))
  let E := constantAlgebra (R := k) (Truncated k 4)
  let F := koszulHomFunctor2 k
  obtain ⟨n,⟨e⟩⟩ := finiteKoszul2_normal_form k X hX hne hrig hcomm
  have hZ : finiteCohomology A (Z⟦-n⟧) :=
    (finiteCohomology A).le_shift (-n) Z (originalResidue_finiteCohomology (data2 k))
  let s : F.obj (Opposite.op (Z⟦-n⟧)) ≅ (F.obj (Opposite.op Z))⟦n⟧ := by
    simpa only [neg_neg] using contravariantShiftIso F Z (-n)
  let v : F.obj (Opposite.op (Z⟦-n⟧)) ≅
      ((toDerived E).obj (regularModule E))⟦n⟧ :=
    s ≪≫ (shiftFunctor (Derived E) n).mapIso (koszulHomResidueImage2 k)
  exact ⟨-n,⟨finiteKoszulReflectIso2 k X (Z⟦-n⟧) hX hZ (e ≪≫ v.symm)⟩⟩

/-- The given genuine DPic action is retained. Its residue image is not an
assumed hypothesis: exactness and the actual rigid normal form prove it. -/
theorem dpicOriginalResidueShift2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    ∃ n : ℤ, Nonempty (
      (dpicModuleEquivalence (dgAlgebra (data2 k)) x).functor.obj
        ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) ≅
      ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))⟦n⟧) := by
  let A := dgAlgebra (data2 k)
  let F := dpicModuleEquivalence A x
  let Z := (toDerived A).obj (trivialModule (data2 k))
  have hY : finiteCohomology A (F.functor.obj Z) :=
    (finiteCohomology_linearEquivalence_iff A A F Z).1
      (originalResidue_finiteCohomology (data2 k))
  have hne : ¬ IsZero (F.functor.obj Z) :=
    nonzero_map_equivalence F Z (originalResidue2_not_isZero k)
  have hcomm : CommutativeEnd (F.functor.obj Z) :=
    commutativeEnd_map_equivalence F Z (originalResidue2_commutativeEnd k)
  have hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (F.functor.obj Z ⟶ (F.functor.obj Z)⟦n⟧) := by
    intro n hn
    exact (equiv_subsingleton_iff (shiftedHomEquivOfAdditiveEquivalence F Z Z n)).1
      (originalResidue2_rigid k n hn)
  exact originalRigidFiniteNormalForm2 k (F.functor.obj Z) hY hne hrig hcomm

end
end MaoLuResidueOrbits

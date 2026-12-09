import MaoLuCentralBimod.DerivedSection

namespace MaoLuCentralBimod
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def shiftedRegular (n : ℤ) : LeftModule (constantAlgebra (R := R) S) :=
  shiftModule (regularModule (constantAlgebra (R := R) S)) n

def shiftedRegularCohomologyIso (n q : ℤ) :
    (moduleCohomology (constantAlgebra (R := R) S) q).obj (shiftedRegular n) ≅
      (constantComplex (R := R) S).X (q+n) :=
  (moduleCohomologyShiftIso (constantAlgebra (R := R) S) n q).app (regularModule _) ≪≫
    constantHomologyIso S (q+n)

def shiftedRegularPeakIso (n : ℤ) :
    (moduleCohomology (constantAlgebra (R := R) S) (-n)).obj (shiftedRegular n) ≅ ModuleCat.of R S :=
  shiftedRegularCohomologyIso n (-n) ≪≫
    eqToIso (congrArg (constantComplex (R := R) S).X (neg_add_cancel n)) ≪≫ zeroPieceIso S

def cohomologyIsoOfModuleDerivedIso (q : ℤ) {M N : LeftModule (constantAlgebra (R := R) S)}
    (e : (toDerived (constantAlgebra (R := R) S)).obj M ≅ (toDerived _).obj N) :
    (moduleCohomology (constantAlgebra (R := R) S) q).obj M ≅ (moduleCohomology _ q).obj N :=
  (derivedCohomologyFactors (constantAlgebra (R := R) S) q).symm.app M ≪≫
    (derivedCohomology _ q).mapIso e ≪≫ (derivedCohomologyFactors _ q).app N

theorem eq_shift_of_derivedIso [Nontrivial S] (n m : ℤ)
    (e : (toDerived (constantAlgebra (R := R) S)).obj (shiftedRegular n) ≅
      (toDerived _).obj (shiftedRegular m)) : n=m := by
  by_contra hnm
  have hd : -n+m≠0 := by omega
  let I : ModuleCat.of R S ≅ (constantComplex (R := R) S).X (-n+m) :=
    (shiftedRegularPeakIso n).symm ≪≫ cohomologyIsoOfModuleDerivedIso (-n) e ≪≫
      shiftedRegularCohomologyIso m (-n)
  have hh : I.hom (1 : S)=I.hom (0 : S) := by
    calc
      I.hom (1 : S)=0 := zeroPiece_eq_zero S (-n+m) hd _
      _=I.hom (0 : S) := I.hom.hom.map_zero.symm
  have hb : Function.Bijective I.hom := by
    rw [←ConcreteCategory.isIso_iff_bijective]
    infer_instance
  exact one_ne_zero (hb.1 hh)

def centralShift (n : ℤ) : Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) :=
  centralBimodule (shiftedRegular (R := R) (S := S) n)

def centralShiftClass (n : ℤ) : Skeleton (DerivedBimodule (constantAlgebra (R := R) S)
    (constantAlgebra (R := R) S)) :=
  toSkeleton ((toDerivedBimodule _ _).obj (centralShift (R := R) (S := S) n))

theorem centralShiftClass_injective [Nontrivial S] :
    Function.Injective (centralShiftClass (R := R) (S := S)) := by
  intro n m h
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp h
  let e' : (centralDerived (R := R) (S := S)).obj ((toDerived _).obj (shiftedRegular n)) ≅
      centralDerived.obj ((toDerived _).obj (shiftedRegular m)) :=
    centralDerivedFactors.app (shiftedRegular n) ≪≫ e ≪≫
      (centralDerivedFactors.app (shiftedRegular m)).symm
  exact eq_shift_of_derivedIso n m (isoOfCentralDerivedIso e')

end
end MaoLuCentralBimod

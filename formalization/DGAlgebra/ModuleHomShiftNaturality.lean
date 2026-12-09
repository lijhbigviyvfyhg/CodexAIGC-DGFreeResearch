import DGAlgebra.ModuleHomNaturality
import DGAlgebra.ModuleHomRightShift
import DGAlgebra.ModuleShiftForget

/-! Naturality in both variables of the shifted Hom cohomology comparison. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleHomRightShiftIso_precomp {M M' : LeftModule A} (f : M' ⟶ M)
    (N : LeftModule A) (n : ℤ) :
    (moduleHomPrecomp f N)⟦n⟧' ≫ (moduleHomRightShiftIso M' N n).hom =
      (moduleHomRightShiftIso M N n).hom ≫ moduleHomPrecomp f (shiftModule N n) := by
  ext p z
  apply Subtype.ext
  change ((Cochain.ofHom f.hom).comp z.val (zero_add (p + n))).rightShift n p rfl =
    (Cochain.ofHom f.hom).comp (z.val.rightShift n p rfl) (zero_add p)
  exact cochain_comp_rightShift _ _ (zero_add (p + n)) n p p rfl rfl

theorem moduleHomRightShiftIso_postcomp (M : LeftModule A) {N N' : LeftModule A}
    (f : N ⟶ N') (n : ℤ) :
    (moduleHomPostcomp M f)⟦n⟧' ≫ (moduleHomRightShiftIso M N' n).hom =
      (moduleHomRightShiftIso M N n).hom ≫
        moduleHomPostcomp M (moduleShiftStrictMap A f n) := by
  ext p z
  apply Subtype.ext
  change (z.val.comp (Cochain.ofHom f.hom) (add_zero (p + n))).rightShift n p rfl =
    (z.val.rightShift n p rfl).comp (Cochain.ofHom (f.hom⟦n⟧')) (add_zero p)
  rw [← cochain_shift_ofHom]
  exact (cochain_rightShift_comp_shift _ _ (add_zero (p + n)) n p p rfl rfl).symm

def moduleHomCohomologyShiftIso (M N : LeftModule A) (n : ℤ) :
    (moduleHomComplex M N).homology n ≅ (moduleHomComplex M (shiftModule N n)).homology 0 :=
  ((Functor.shiftIso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0)
    n 0 n (add_zero n)).app (moduleHomComplex M N)).symm ≪≫
    (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).mapIso (moduleHomRightShiftIso M N n)

@[reassoc]
theorem moduleHomCohomologyShiftIso_precomp {M M' : LeftModule A} (f : M' ⟶ M)
    (N : LeftModule A) (n : ℤ) :
    homologyMap (moduleHomPrecomp f N) n ≫ (moduleHomCohomologyShiftIso M' N n).hom =
      (moduleHomCohomologyShiftIso M N n).hom ≫
        homologyMap (moduleHomPrecomp f (shiftModule N n)) 0 := by
  dsimp only [moduleHomCohomologyShiftIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  have hnat : homologyMap (moduleHomPrecomp f N) n ≫
      ((Functor.shiftIso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0)
        n 0 n (add_zero n)).app (moduleHomComplex M' N)).inv =
    ((Functor.shiftIso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0)
      n 0 n (add_zero n)).app (moduleHomComplex M N)).inv ≫
        homologyMap ((moduleHomPrecomp f N)⟦n⟧') 0 :=
    (Functor.shiftIso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0)
      n 0 n (add_zero n)).inv.naturality (moduleHomPrecomp f N)
  rw [← Category.assoc, hnat, Category.assoc]
  change _ ≫ ((homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).map
    ((moduleHomPrecomp f N)⟦n⟧') ≫ _) = _
  simp only [Category.assoc]
  apply congrArg (fun k =>
    ((Functor.shiftIso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0)
      n 0 n (add_zero n)).app (moduleHomComplex M N)).inv ≫ k)
  simpa only [Functor.map_comp] using
    congrArg ((homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).map)
      (moduleHomRightShiftIso_precomp f N n)

@[reassoc]
theorem moduleHomCohomologyShiftIso_postcomp (M : LeftModule A) {N N' : LeftModule A}
    (f : N ⟶ N') (n : ℤ) :
    homologyMap (moduleHomPostcomp M f) n ≫ (moduleHomCohomologyShiftIso M N' n).hom =
      (moduleHomCohomologyShiftIso M N n).hom ≫
        homologyMap (moduleHomPostcomp M (moduleShiftStrictMap A f n)) 0 := by
  dsimp only [moduleHomCohomologyShiftIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  have hnat : homologyMap (moduleHomPostcomp M f) n ≫
      ((Functor.shiftIso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0)
        n 0 n (add_zero n)).app (moduleHomComplex M N')).inv =
    ((Functor.shiftIso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0)
      n 0 n (add_zero n)).app (moduleHomComplex M N)).inv ≫
        homologyMap ((moduleHomPostcomp M f)⟦n⟧') 0 :=
    (Functor.shiftIso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0)
      n 0 n (add_zero n)).inv.naturality (moduleHomPostcomp M f)
  rw [← Category.assoc, hnat, Category.assoc]
  change _ ≫ ((homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).map
    ((moduleHomPostcomp M f)⟦n⟧') ≫ _) = _
  simp only [Category.assoc]
  apply congrArg (fun k =>
    ((Functor.shiftIso (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0)
      n 0 n (add_zero n)).app (moduleHomComplex M N)).inv ≫ k)
  simpa only [Functor.map_comp] using
    congrArg ((homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).map)
      (moduleHomRightShiftIso_postcomp M f n)

end DGAlgebra

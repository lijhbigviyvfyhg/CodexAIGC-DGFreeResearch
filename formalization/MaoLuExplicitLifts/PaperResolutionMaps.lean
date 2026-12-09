import MaoLuExplicitLifts.SemilinearModules

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory DGAlgebra
noncomputable section
variable {R : Type} [CommRing R]

def originalDGEnd1 (a b : R) : dgAlgebra (data1 R) ⟶ dgAlgebra (data1 R) :=
  homogeneousDGMap (data1 R) (data1 R) (triangular1 a b) (triangular1_gen_degree a b) (triangular1_d a b)

def originalDGEnd2 (a b c : R) : dgAlgebra (data2 R) ⟶ dgAlgebra (data2 R) :=
  homogeneousDGMap (data2 R) (data2 R) (triangular2 a b c) (triangular2_gen_degree a b c) (triangular2_d a b c)

def originalResolutionModuleMap1 (a b : R) :
    vectorModule (semiFree1 R) ⟶ (restrictScalars (originalDGEnd1 a b)).obj (vectorModule (semiFree1 R)) :=
  semilinearModuleMap (semiFree1 R) (semiFree1 R) (triangular1 a b)
    (triangular1_gen_degree a b) (triangular1_d a b) (triangularVector1 a b)
    (fun _ _ hv => triangularVector1_zDegree a b hv)
    (triangularVector1_d a b) (triangularVector1_semilinear a b)

def originalResolutionModuleMap2 (a b c : R) :
    vectorModule (semiFree2 R) ⟶ (restrictScalars (originalDGEnd2 a b c)).obj (vectorModule (semiFree2 R)) :=
  semilinearModuleMap (semiFree2 R) (semiFree2 R) (triangular2 a b c)
    (triangular2_gen_degree a b c) (triangular2_d a b c) (triangularVector2 a b c)
    (fun _ _ hv => triangularVector2_zDegree a b c hv)
    (triangularVector2_d a b c) (triangularVector2_semilinear a b c)

theorem originalResolutionModuleMap1_value (a b : R) (q : ℤ) (v : zVectorPiece R 3 q) :
    ((originalResolutionModuleMap1 a b).hom.f q v).val = triangularVector1 a b v.val := rfl

theorem originalResolutionModuleMap2_value (a b c : R) (q : ℤ) (v : zVectorPiece R 4 q) :
    ((originalResolutionModuleMap2 a b c).hom.f q v).val = triangularVector2 a b c v.val := rfl

end

noncomputable section
variable {k : Type} [Field k]

theorem originalDGAut1_hom (a : k) (ha : a ≠ 0) (b : k) :
    (originalDGAut1 a ha b).hom = originalDGEnd1 a b := rfl

theorem originalDGAut2_hom (a : k) (ha : a ≠ 0) (b c : k) :
    (originalDGAut2 a ha b c).hom = originalDGEnd2 a b c := rfl

def originalResolutionModuleIso1 (a : k) (ha : a ≠ 0) (b : k) :
    vectorModule (semiFree1 k) ≅
      (restrictScalars (originalDGAut1 a ha b).hom).obj (vectorModule (semiFree1 k)) :=
  semilinearModuleIso (semiFree1 k) (semiFree1 k) (triangular1 a b)
    (triangular1_gen_degree a b) (triangular1_d a b) (triangularVectorEquiv1 a ha b)
    (fun _ _ hv => triangularVector1_zDegree a b hv)
    (fun _ _ hv => triangularVector1_zDegree a⁻¹ (-b/a^3) hv)
    (triangularVector1_d a b) (triangularVector1_semilinear a b)

def originalResolutionModuleIso2 (a : k) (ha : a ≠ 0) (b c : k) :
    vectorModule (semiFree2 k) ≅
      (restrictScalars (originalDGAut2 a ha b c).hom).obj (vectorModule (semiFree2 k)) :=
  semilinearModuleIso (semiFree2 k) (semiFree2 k) (triangular2 a b c)
    (triangular2_gen_degree a b c) (triangular2_d a b c) (triangularVectorEquiv2 a ha b c)
    (fun _ _ hv => triangularVector2_zDegree a b c hv)
    (fun _ _ hv => triangularVector2_zDegree a⁻¹ (-b/a^3) ((2*b^2-a*c)/a^5) hv)
    (triangularVector2_d a b c) (triangularVector2_semilinear a b c)

theorem originalResolutionModuleIso1_hom (a : k) (ha : a ≠ 0) (b : k) :
    (originalResolutionModuleIso1 a ha b).hom = originalResolutionModuleMap1 a b := rfl

theorem originalResolutionModuleIso2_hom (a : k) (ha : a ≠ 0) (b c : k) :
    (originalResolutionModuleIso2 a ha b c).hom = originalResolutionModuleMap2 a b c := rfl

end
end MaoLuExplicitLifts

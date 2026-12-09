import MaoLuFreeDiagonal.A2Leading

namespace MaoLuFreeDiagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt
open CochainComplex.HomComplex
noncomputable section
variable (R : Type) [CommRing R]
set_option maxHeartbeats 300000

def a2Augmentation : (P2 R).X ⟶ (A2 R).X := (diagonalAugmentation2 R).hom

def a2Section : (A2 R).X ⟶ (P2 R).X := diagonalSection4 (paperMaurerTriple2 R)

def kernelMap : (P2 R).X ⟶ (P2 R).X :=
  𝟙 (P2 R).X-(a2Augmentation R) ≫ (a2Section R)

theorem kernelMap_comp_augmentation : kernelMap R ≫ (a2Augmentation R)=0 := by
  change (𝟙 (P2 R).X-(a2Augmentation R) ≫ (a2Section R)) ≫
    (a2Augmentation R)=0
  rw [Preadditive.sub_comp,Category.id_comp,Category.assoc]
  have hs := diagonalSection4_augmentation (paperMaurerTriple2 R)
  change (a2Section R) ≫ (a2Augmentation R)=𝟙 (A2 R).X at hs
  rw [hs,Category.comp_id,sub_self]

theorem kernelMap_first_ker (q : ℤ) (v : (P2 R).X.X q) :
    (multiplication (A2 R)).f q ((kernelMap R).f q v 0)=0 := by
  have he := congrArg (fun f : (P2 R).X ⟶ (A2 R).X => f.f q v) (kernelMap_comp_augmentation R)
  change (a2Augmentation R).f q ((kernelMap R).f q v)=0 at he
  exact (diagonalFiniteAugmentation4_apply (paperMaurerTriple2 R) q ((kernelMap R).f q v)).symm.trans he

def firstCoefficient (q : ℤ) : (P2 R).X.X q →ₗ[R] (E2 R).X.X q where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def homotopyLinear (q p : ℤ) (h : q-1=p) : (P2 R).X.X q →ₗ[R] (P2 R).X.X p :=
  (formVector R p).comp ((nativeCut (data2 R) q p h).comp
    ((firstCoefficient R q).comp ((kernelMap R).f q).hom))

theorem homotopyLinear_first (q p : ℤ) (h : q-1=p) (v : (P2 R).X.X q) :
    homotopyLinear R q p h v 0=0 := rfl

theorem d_homotopyLinear_first (p q : ℤ) (h : p+1=q) (hp : q-1=p) (v : (P2 R).X.X q) :
    (P2 R).X.d p q (homotopyLinear R q p hp v) 0=(kernelMap R).f q v 0 := by
  change (P2 R).X.d p q (formVector R p
    (nativeCut (data2 R) q p hp ((kernelMap R).f q v 0))) 0=_
  rw [form_d_leading R p q h]
  exact nativeCut_boundary (data2 R) p q h hp _ (kernelMap_first_ker R q v)

theorem a2_homotopy_identity (q : ℤ) (v : (P2 R).X.X q) :
    (kernelMap R).f q v=
      (P2 R).X.d (q-1) q (homotopyLinear R q (q-1) rfl v)+
        homotopyLinear R (q+1) q (by omega) ((P2 R).X.d q (q+1) v) := by
  let y : (P2 R).X.X q := (kernelMap R).f q v-
    (P2 R).X.d (q-1) q (homotopyLinear R q (q-1) rfl v)-
      homotopyLinear R (q+1) q (by omega) ((P2 R).X.d q (q+1) v)
  have hy0 : y 0=0 := by
    change (kernelMap R).f q v 0-
      (P2 R).X.d (q-1) q (homotopyLinear R q (q-1) rfl v) 0-
        homotopyLinear R (q+1) q (by omega) ((P2 R).X.d q (q+1) v) 0=0
    rw [d_homotopyLinear_first R (q-1) q (by omega) rfl,homotopyLinear_first,sub_self,sub_zero]
  have hdd : (P2 R).X.d q (q+1) ((P2 R).X.d (q-1) q (homotopyLinear R q (q-1) rfl v))=0 :=
    congrArg (fun f : (P2 R).X.X (q-1) ⟶ (P2 R).X.X (q+1) => f (homotopyLinear R q (q-1) rfl v))
      ((P2 R).X.d_comp_d (q-1) q (q+1))
  have hkc : (P2 R).X.d q (q+1) ((kernelMap R).f q v)=
      (kernelMap R).f (q+1) ((P2 R).X.d q (q+1) v) :=
    congrArg (fun f : (P2 R).X.X q ⟶ (P2 R).X.X (q+1) => f v) ((kernelMap R).comm q (q+1))
  have hyd : (P2 R).X.d q (q+1) y 0=0 := by
    change ((P2 R).X.d q (q+1) ((kernelMap R).f q v-
      (P2 R).X.d (q-1) q (homotopyLinear R q (q-1) rfl v)-
        homotopyLinear R (q+1) q (by omega) ((P2 R).X.d q (q+1) v))) 0=0
    rw [map_sub,map_sub,hdd,hkc]
    change (kernelMap R).f (q+1) ((P2 R).X.d q (q+1) v) 0-0-
      (P2 R).X.d q (q+1) (homotopyLinear R (q+1) q (by omega) ((P2 R).X.d q (q+1) v)) 0=0
    rw [d_homotopyLinear_first R q (q+1) rfl (by omega),sub_zero,sub_self]
  have hy : y=0 := leading_zero_injective R q y hy0 hyd
  apply sub_eq_zero.mp
  simpa only [sub_add_eq_sub_sub] using hy

def a2HomotopyCochain : Cochain (P2 R).X (P2 R).X (-1) :=
  Cochain.mk fun q p h => ModuleCat.ofHom (homotopyLinear R q p (by omega))

theorem a2_delta_homotopy : δ (-1) 0 (a2HomotopyCochain R)=Cochain.ofHom (kernelMap R) := by
  apply Cochain.ext
  intro p q h
  obtain rfl : q=p := by omega
  rw [δ_v (-1) 0 (by omega) _ q q (add_zero q) (q-1) (q+1) (by omega) rfl]
  simp only [Int.negOnePow_zero,one_smul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (P2 R).X.d (q-1) q (homotopyLinear R q (q-1) rfl v)+
    homotopyLinear R (q+1) q (by omega) ((P2 R).X.d q (q+1) v)=(kernelMap R).f q v
  exact (a2_homotopy_identity R q v).symm

def a2Contraction : Homotopy (𝟙 (P2 R).X)
    ((a2Augmentation R) ≫ (a2Section R)) :=
  (Cochain.equivHomotopy _ _).symm ⟨a2HomotopyCochain R,by
    rw [a2_delta_homotopy]
    simp only [kernelMap,Cochain.ofHom_sub,sub_add_cancel]⟩

def a2HomotopyEquiv : HomotopyEquiv (P2 R).X (A2 R).X where
  hom := (a2Augmentation R)
  inv := (a2Section R)
  homotopyHomInvId := (a2Contraction R).symm
  homotopyInvHomId := Homotopy.ofEq (diagonalSection4_augmentation (paperMaurerTriple2 R))

theorem diagonalAugmentation2_quasiIso : IsQuasiIso (diagonalAugmentation2 R) :=
  inferInstanceAs (QuasiIso (a2HomotopyEquiv R).hom)

def a2DiagonalResolution : KProjectiveResolution (diagonal (A2 R)) :=
  MaoLuCY.tripleDiagonalResolutionOfQuasiIso (A2 R) (paperMaurerTriple2 R) (diagonalAugmentation2_quasiIso R)

/-- Actual unconditional identification of the A₂ inverse dual with the independent right diagonal. -/
def a2InverseDualIso : inverseDualRightDerived (A2 R) ≅ MaoLuCY.diagonalRightDerived (A2 R) :=
  MaoLuCY.inverseDualTripleIsoOfQuasiIso (A2 R) (paperMaurerTriple2 R) (diagonalAugmentation2_quasiIso R)

end
end MaoLuFreeDiagonal

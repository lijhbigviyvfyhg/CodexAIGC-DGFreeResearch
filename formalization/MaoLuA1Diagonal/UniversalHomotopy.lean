import MaoLuA1Diagonal.UniversalLeading

namespace MaoLuA1Diagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuFreeDiagonal
open CochainComplex.HomComplex
noncomputable section
variable (R : Type) [CommRing R]
set_option maxHeartbeats 300000

def u1KernelMap : (U1 R).X ⟶ (U1 R).X :=
  𝟙 (U1 R).X-(u1AugmentationChain R) ≫ (u1Section R)

theorem u1KernelMap_comp_augmentation : u1KernelMap R ≫ (u1AugmentationChain R)=0 := by
  change (𝟙 (U1 R).X-(u1AugmentationChain R) ≫ (u1Section R)) ≫
    (u1AugmentationChain R)=0
  rw [Preadditive.sub_comp,Category.id_comp,Category.assoc]
  have hs := u1Section_augmentation R
  change (u1Section R) ≫ (u1AugmentationChain R)=𝟙 (A1 R).X at hs
  rw [hs,Category.comp_id,sub_self]

theorem u1KernelMap_first_ker (q : ℤ) (v : (U1 R).X.X q) :
    (multiplication (A1 R)).f q ((u1KernelMap R).f q v 0)=0 := by
  have he := congrArg (fun f : (U1 R).X ⟶ (A1 R).X => f.f q v) (u1KernelMap_comp_augmentation R)
  change (u1AugmentationChain R).f q ((u1KernelMap R).f q v)=0 at he
  exact (u1Augmentation_apply R q ((u1KernelMap R).f q v)).symm.trans he

def u1FirstCoefficient (q : ℤ) : (U1 R).X.X q →ₗ[R] (E1 R).X.X q where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def u1HomotopyLinear (q p : ℤ) (h : q-1=p) : (U1 R).X.X q →ₗ[R] (U1 R).X.X p :=
  (universalForm R p).comp ((nativeCut (data1 R) q p h).comp
    ((u1FirstCoefficient R q).comp ((u1KernelMap R).f q).hom))

theorem u1HomotopyLinear_first (q p : ℤ) (h : q-1=p) (v : (U1 R).X.X q) :
    u1HomotopyLinear R q p h v 0=0 := rfl

theorem d_u1HomotopyLinear_first (p q : ℤ) (h : p+1=q) (hp : q-1=p) (v : (U1 R).X.X q) :
    (U1 R).X.d p q (u1HomotopyLinear R q p hp v) 0=(u1KernelMap R).f q v 0 := by
  change (U1 R).X.d p q (universalForm R p
    (nativeCut (data1 R) q p hp ((u1KernelMap R).f q v 0))) 0=_
  rw [u1_form_d_leading R p q h]
  exact nativeCut_boundary (data1 R) p q h hp _ (u1KernelMap_first_ker R q v)

theorem u1_homotopy_identity (q : ℤ) (v : (U1 R).X.X q) :
    (u1KernelMap R).f q v=
      (U1 R).X.d (q-1) q (u1HomotopyLinear R q (q-1) rfl v)+
        u1HomotopyLinear R (q+1) q (by omega) ((U1 R).X.d q (q+1) v) := by
  let y : (U1 R).X.X q := (u1KernelMap R).f q v-
    (U1 R).X.d (q-1) q (u1HomotopyLinear R q (q-1) rfl v)-
      u1HomotopyLinear R (q+1) q (by omega) ((U1 R).X.d q (q+1) v)
  have hy0 : y 0=0 := by
    change (u1KernelMap R).f q v 0-
      (U1 R).X.d (q-1) q (u1HomotopyLinear R q (q-1) rfl v) 0-
        u1HomotopyLinear R (q+1) q (by omega) ((U1 R).X.d q (q+1) v) 0=0
    rw [d_u1HomotopyLinear_first R (q-1) q (by omega) rfl,u1HomotopyLinear_first,sub_self,sub_zero]
  have hdd : (U1 R).X.d q (q+1) ((U1 R).X.d (q-1) q (u1HomotopyLinear R q (q-1) rfl v))=0 :=
    congrArg (fun f : (U1 R).X.X (q-1) ⟶ (U1 R).X.X (q+1) => f (u1HomotopyLinear R q (q-1) rfl v))
      ((U1 R).X.d_comp_d (q-1) q (q+1))
  have hkc : (U1 R).X.d q (q+1) ((u1KernelMap R).f q v)=
      (u1KernelMap R).f (q+1) ((U1 R).X.d q (q+1) v) :=
    congrArg (fun f : (U1 R).X.X q ⟶ (U1 R).X.X (q+1) => f v) ((u1KernelMap R).comm q (q+1))
  have hyd : (U1 R).X.d q (q+1) y 0=0 := by
    change ((U1 R).X.d q (q+1) ((u1KernelMap R).f q v-
      (U1 R).X.d (q-1) q (u1HomotopyLinear R q (q-1) rfl v)-
        u1HomotopyLinear R (q+1) q (by omega) ((U1 R).X.d q (q+1) v))) 0=0
    rw [map_sub,map_sub,hdd,hkc]
    change (u1KernelMap R).f (q+1) ((U1 R).X.d q (q+1) v) 0-0-
      (U1 R).X.d q (q+1) (u1HomotopyLinear R (q+1) q (by omega) ((U1 R).X.d q (q+1) v)) 0=0
    rw [d_u1HomotopyLinear_first R q (q+1) rfl (by omega),sub_zero,sub_self]
  have hy : y=0 := u1_leading_zero_injective R q y hy0 hyd
  apply sub_eq_zero.mp
  simpa only [sub_add_eq_sub_sub] using hy

def u1HomotopyCochain : Cochain (U1 R).X (U1 R).X (-1) :=
  Cochain.mk fun q p h => ModuleCat.ofHom (u1HomotopyLinear R q p (by omega))

theorem u1_delta_homotopy : δ (-1) 0 (u1HomotopyCochain R)=Cochain.ofHom (u1KernelMap R) := by
  apply Cochain.ext
  intro p q h
  obtain rfl : q=p := by omega
  rw [δ_v (-1) 0 (by omega) _ q q (add_zero q) (q-1) (q+1) (by omega) rfl]
  simp only [Int.negOnePow_zero,one_smul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (U1 R).X.d (q-1) q (u1HomotopyLinear R q (q-1) rfl v)+
    u1HomotopyLinear R (q+1) q (by omega) ((U1 R).X.d q (q+1) v)=(u1KernelMap R).f q v
  exact (u1_homotopy_identity R q v).symm

def u1Contraction : Homotopy (𝟙 (U1 R).X)
    ((u1AugmentationChain R) ≫ (u1Section R)) :=
  (Cochain.equivHomotopy _ _).symm ⟨u1HomotopyCochain R,by
    rw [u1_delta_homotopy]
    simp only [u1KernelMap,Cochain.ofHom_sub,sub_add_cancel]⟩

def u1HomotopyEquiv : HomotopyEquiv (U1 R).X (A1 R).X where
  hom := (u1AugmentationChain R)
  inv := (u1Section R)
  homotopyHomInvId := (u1Contraction R).symm
  homotopyInvHomId := Homotopy.ofEq (u1Section_augmentation R)

theorem u1Augmentation_quasiIso : IsQuasiIso (u1Augmentation R) :=
  inferInstanceAs (QuasiIso (u1HomotopyEquiv R).hom)

end
end MaoLuA1Diagonal

import MaoLuInvariants.LocalAlgebra
import MaoLu41.RawCoordinates

namespace MaoLuInvariants
open MaoLuExt MaoLu41 Polynomial
noncomputable section
variable {k : Type} [Field k]

theorem hom_coords3 (f : Truncated k 3 →ₐ[k] Truncated k 3) (x : Truncated k 3) :
    coord 0 (f x)=coord 0 x ∧
    coord 1 (f x)=coord 1 x*coord 1 (f (root k 3)) ∧
    coord 2 (f x)=coord 1 x*coord 2 (f (root k 3))+coord 2 x*(coord 1 (f (root k 3)))^2 := by
  have he : f x=algebraMap k _ (coord 0 x)+coord 1 x • f (root k 3)+coord 2 x • (f (root k 3))^2 := by
    conv_lhs => rw [expand3 x]
    simp only [map_add,AlgHom.commutes,map_smul,map_pow]
  rw [he]
  have h0 := hom_root_constant3 f
  simp only [map_add,map_smul,smul_eq_mul,coord_scalar,Fin.val_zero,Fin.val_one,
    Fin.reduceFinMk,ne_eq,one_ne_zero,OfNat.ofNat_ne_zero,ite_true,ite_false,mul_one,mul_zero]
  simp only [pow_two,(coords_mul3 _ _).1,(coords_mul3 _ _).2.1,(coords_mul3 _ _).2.2,h0,
    zero_mul,mul_zero,add_zero,zero_add]
  norm_num

theorem hom_coords4 (f : Truncated k 4 →ₐ[k] Truncated k 4) (x : Truncated k 4) :
    coord 0 (f x)=coord 0 x ∧
    coord 1 (f x)=coord 1 x*coord 1 (f (root k 4)) ∧
    coord 2 (f x)=coord 1 x*coord 2 (f (root k 4))+coord 2 x*(coord 1 (f (root k 4)))^2 ∧
    coord 3 (f x)=coord 1 x*coord 3 (f (root k 4))+
      coord 2 x*(2*coord 1 (f (root k 4))*coord 2 (f (root k 4)))+
      coord 3 x*(coord 1 (f (root k 4)))^3 := by
  have he : f x=algebraMap k _ (coord 0 x)+coord 1 x • f (root k 4)+coord 2 x • (f (root k 4))^2+
      coord 3 x • (f (root k 4))^3 := by
    conv_lhs => rw [expand4 x]
    simp only [map_add,AlgHom.commutes,map_smul,map_pow]
  rw [he]
  have h0 := hom_root_constant4 f
  have hp : (f (root k 4))^3=f (root k 4)*f (root k 4)*f (root k 4) := by ring
  simp only [map_add,map_smul,smul_eq_mul,coord_scalar,Fin.val_zero,Fin.val_one,
    Fin.reduceFinMk,ne_eq,one_ne_zero,OfNat.ofNat_ne_zero,ite_true,ite_false,mul_one,mul_zero,hp]
  simp only [pow_two,(coords_mul4 _ _).1,(coords_mul4 _ _).2.1,(coords_mul4 _ _).2.2.1,
    (coords_mul4 _ _).2.2.2,h0,zero_mul,mul_zero,add_zero,zero_add]
  norm_num <;> ring

def subst3 (a b : k) : Truncated k 3 →ₐ[k] Truncated k 3 :=
  AdjoinRoot.liftHom _ (parameter3 a b) (by simpa using parameter3_cube a b)

def subst4 (a b c : k) : Truncated k 4 →ₐ[k] Truncated k 4 :=
  AdjoinRoot.liftHom _ (parameter4 a b c) (by simpa using parameter4_fourth a b c)

@[simp] theorem subst3_root (a b : k) : subst3 a b (root k 3)=parameter3 a b :=
  AdjoinRoot.liftHom_root _ _

@[simp] theorem subst4_root (a b c : k) : subst4 a b c (root k 4)=parameter4 a b c :=
  AdjoinRoot.liftHom_root _ _

theorem subst3_comp (a b d e : k) :
    (subst3 a b).comp (subst3 d e)=subst3 (d*a) (d*b+e*a^2) := by
  apply hom_ext
  apply coord_ext
  intro j
  change coord j (subst3 a b (subst3 d e (root k 3)))=coord j (subst3 (d*a) (d*b+e*a^2) (root k 3))
  rw [subst3_root,subst3_root]
  have h := hom_coords3 (subst3 a b) (parameter3 d e)
  fin_cases j
  · simpa using h.1
  · simpa using h.2.1
  · simpa using h.2.2

theorem subst4_comp (a b c d e f : k) :
    (subst4 a b c).comp (subst4 d e f)=subst4 (d*a) (d*b+e*a^2) (d*c+2*e*a*b+f*a^3) := by
  apply hom_ext
  apply coord_ext
  intro j
  change coord j (subst4 a b c (subst4 d e f (root k 4)))=
    coord j (subst4 (d*a) (d*b+e*a^2) (d*c+2*e*a*b+f*a^3) (root k 4))
  rw [subst4_root,subst4_root]
  have h := hom_coords4 (subst4 a b c) (parameter4 d e f)
  fin_cases j
  · simpa using h.1
  · simpa using h.2.1
  · simpa using h.2.2.1
  · simpa [mul_assoc,mul_left_comm,mul_comm] using h.2.2.2

theorem subst3_id : subst3 (1 : k) 0=AlgHom.id k (Truncated k 3) := by
  apply hom_ext
  simp [parameter3]

theorem subst4_id : subst4 (1 : k) 0 0=AlgHom.id k (Truncated k 4) := by
  apply hom_ext
  simp [parameter4]

def groupSubst1 (g : G1 k) := subst3 (g.a : k) (b1 g)
def groupSubst2 (g : G2 k) := subst4 (g.a : k) (b2 g) (c2 g)

/-- Polynomial substitution reverses the paper's row-matrix product. -/
theorem groupSubst1_mul (g h : G1 k) :
    groupSubst1 (g*h)=(groupSubst1 h).comp (groupSubst1 g) := by
  simp only [groupSubst1,subst3_comp,b1_mul]
  rfl

theorem groupSubst2_mul (g h : G2 k) :
    groupSubst2 (g*h)=(groupSubst2 h).comp (groupSubst2 g) := by
  simp only [groupSubst2,subst4_comp,b2_mul,c2_mul]
  rfl

@[simp] theorem groupSubst1_one : groupSubst1 (1 : G1 k)=AlgHom.id k _ := by
  simpa [groupSubst1,b1] using (subst3_id (k:=k))

@[simp] theorem groupSubst2_one : groupSubst2 (1 : G2 k)=AlgHom.id k _ := by
  simpa [groupSubst2,b2,c2] using (subst4_id (k:=k))

def parameterAut1 (g : G1 k) : Truncated k 3 ≃ₐ[k] Truncated k 3 where
  __ := groupSubst1 g
  invFun := groupSubst1 g⁻¹
  left_inv x := by
    have h := DFunLike.congr_fun (groupSubst1_mul g g⁻¹).symm x
    simpa using h
  right_inv x := by
    have h := DFunLike.congr_fun (groupSubst1_mul g⁻¹ g).symm x
    simpa using h

def parameterAut2 (g : G2 k) : Truncated k 4 ≃ₐ[k] Truncated k 4 where
  __ := groupSubst2 g
  invFun := groupSubst2 g⁻¹
  left_inv x := by
    have h := DFunLike.congr_fun (groupSubst2_mul g g⁻¹).symm x
    simpa using h
  right_inv x := by
    have h := DFunLike.congr_fun (groupSubst2_mul g⁻¹ g).symm x
    simpa using h

end
end MaoLuInvariants

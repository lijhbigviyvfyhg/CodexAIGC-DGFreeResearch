import MaoLuDual.RegularVectorMaps
import MaoLuDual.Twist

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def vectorEntry (E : DGAlgebra.Algebra R) (n : ℕ) {r : ℤ}
    (γ : aLinearCochains (regularModule E) (regularModule E) r) (i j : Fin n) :
    aLinearCochains (regularVectorModule E n) (regularVectorModule E n) r :=
  moduleCochainComp
    (moduleCochainComp (strictMapToModuleCocycle (regularVectorEval E n i)).val γ (zero_add r))
    (strictMapToModuleCocycle (regularVectorInj E n j)).val (add_zero r)

theorem vectorEntry_v (E : DGAlgebra.Algebra R) (n : ℕ) {r : ℤ}
    (γ : aLinearCochains (regularModule E) (regularModule E) r) (i j : Fin n)
    (p q : ℤ) (h : p+r=q) (v : Fin n → E.X.X p) :
    (vectorEntry E n γ i j).val.v p q h v=
      (Pi.single j (γ.val.v p q h (v i)) : Fin n → E.X.X q) := by
  change (((Cochain.ofHom (regularVectorEval E n i).hom).comp γ.val (zero_add r)).comp
    (Cochain.ofHom (regularVectorInj E n j).hom) (add_zero r)).v p q h v=_
  rw [Cochain.comp_v _ _ (add_zero r) p q q h (by omega),
    Cochain.comp_v _ _ (zero_add r) p p q (by omega) h]
  rfl

def vectorPerturbation3 (E : DGAlgebra.Algebra R)
    (z a : aLinearCochains (regularModule E) (regularModule E) 1) :
    aLinearCochains (regularVectorModule E 3) (regularVectorModule E 3) 1 :=
  vectorEntry E 3 z 1 0+vectorEntry E 3 a 2 0+vectorEntry E 3 z 2 1

theorem vectorPerturbation3_v (E : DGAlgebra.Algebra R)
    (z a : aLinearCochains (regularModule E) (regularModule E) 1)
    (p q : ℤ) (h : p+1=q) (v : Fin 3 → E.X.X p) :
    (vectorPerturbation3 E z a).val.v p q h v=
      ![z.val.v p q h (v 1)+a.val.v p q h (v 2),z.val.v p q h (v 2),0] := by
  change (vectorEntry E 3 z 1 0).val.v p q h v+
      (vectorEntry E 3 a 2 0).val.v p q h v+
      (vectorEntry E 3 z 2 1).val.v p q h v=_
  rw [vectorEntry_v,vectorEntry_v,vectorEntry_v]
  change (fun t : Fin 3 => (Pi.single 0 (z.val.v p q h (v 1)) : Fin 3 → E.X.X q) t+
    (Pi.single 0 (a.val.v p q h (v 2)) : Fin 3 → E.X.X q) t+
    (Pi.single 1 (z.val.v p q h (v 2)) : Fin 3 → E.X.X q) t)=_
  funext t
  fin_cases t <;> simp [Pi.single_apply]

def vectorPerturbation4 (E : DGAlgebra.Algebra R)
    (z a b : aLinearCochains (regularModule E) (regularModule E) 1) :
    aLinearCochains (regularVectorModule E 4) (regularVectorModule E 4) 1 :=
  vectorEntry E 4 z 1 0+vectorEntry E 4 a 2 0+vectorEntry E 4 z 2 1+
    vectorEntry E 4 b 3 0+vectorEntry E 4 a 3 1+vectorEntry E 4 z 3 2

theorem vectorPerturbation4_v (E : DGAlgebra.Algebra R)
    (z a b : aLinearCochains (regularModule E) (regularModule E) 1)
    (p q : ℤ) (h : p+1=q) (v : Fin 4 → E.X.X p) :
    (vectorPerturbation4 E z a b).val.v p q h v=
      ![z.val.v p q h (v 1)+a.val.v p q h (v 2)+b.val.v p q h (v 3),
        z.val.v p q h (v 2)+a.val.v p q h (v 3),z.val.v p q h (v 3),0] := by
  change (vectorEntry E 4 z 1 0).val.v p q h v+
      (vectorEntry E 4 a 2 0).val.v p q h v+
      (vectorEntry E 4 z 2 1).val.v p q h v+
      (vectorEntry E 4 b 3 0).val.v p q h v+
      (vectorEntry E 4 a 3 1).val.v p q h v+
      (vectorEntry E 4 z 3 2).val.v p q h v=_
  rw [vectorEntry_v,vectorEntry_v,vectorEntry_v,vectorEntry_v,vectorEntry_v,vectorEntry_v]
  change (fun t : Fin 4 => (Pi.single 0 (z.val.v p q h (v 1)) : Fin 4 → E.X.X q) t+
    (Pi.single 0 (a.val.v p q h (v 2)) : Fin 4 → E.X.X q) t+
    (Pi.single 1 (z.val.v p q h (v 2)) : Fin 4 → E.X.X q) t+
    (Pi.single 0 (b.val.v p q h (v 3)) : Fin 4 → E.X.X q) t+
    (Pi.single 1 (a.val.v p q h (v 3)) : Fin 4 → E.X.X q) t+
    (Pi.single 2 (z.val.v p q h (v 3)) : Fin 4 → E.X.X q) t)=_
  funext t
  fin_cases t <;> simp [Pi.single_apply]

theorem cochainDifferentialOne_apply {C : DGAlgebra.Complex.{u,u} R}
    (γ : Cochain C C 1) (p : ℤ) (x : C.X p) :
    (δ 1 2 γ).v p (p+1+1) (by omega) x=
      C.d (p+1) (p+1+1) (γ.v p (p+1) rfl x)+
        γ.v (p+1) (p+1+1) rfl (C.d p (p+1) x) := by
  rw [δ_v 1 2 (by omega) γ p (p+1+1) (by omega) (p+1) (p+1) (by omega) rfl]
  have htwo : (2:ℤ).negOnePow=1 := rfl
  rw [htwo,one_smul]
  rfl

end
end MaoLuDual

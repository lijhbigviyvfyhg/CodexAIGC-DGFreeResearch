import MaoLuRetracts.HomotopyFiniteModel
import MaoLuRetracts.TruncatedRetractTilting

namespace MaoLuRetracts.Examples
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
local instance retractExamplesDerivedCategory (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

def rational_null_nilpotent1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 3) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := ℚ)).toRingHom)) (f : End L) (hf : Homotopy f 0) :=
  nullHomotopy_nilpotent L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := ℚ)).toRingHom) hmin 3 (constant3_kernel_cube ℚ) f hf

def rational_homotopy_idempotent1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 3) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := ℚ)).toRingHom)) (e : End ((HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3)) (ComplexShape.up ℤ)).obj L)) (he : e≫e=e) :=
  truncated3_strict_idempotent_lift ℚ L rank b hmin e he

def rational_derived_idempotent1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 3) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := ℚ)).toRingHom)) (hfinite : Set.Finite (Function.support rank))
    (e : End ((DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated ℚ 3))).obj L)) (he : e≫e=e) :=
  derived_strict_idempotent_lift L rank b hfinite (RingHom.ker (MaoLuInvariants.constant3 (k := ℚ)).toRingHom) hmin 3 (constant3_kernel_cube ℚ) e he

def rational_homotopy_retract1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 3) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : HomotopyCategory (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3)) (ComplexShape.up ℤ))
    (j : X⟶(HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3)) (ComplexShape.up ℤ)).obj L) (s : (HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3)) (ComplexShape.up ℤ)).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated3_homotopy_retract_model ℚ L rank b hfinite X j s hjs

def rational_derived_retract1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 3) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3)))
    (j : X⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated ℚ 3))).obj L) (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated ℚ 3))).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated3_derived_retract_model ℚ L rank b hfinite X j s hjs

def rational_tilting_retract1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 3) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (P : MaoLuBimod.DerivedBimodule (MaoLuKoszulDual.constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) (MaoLuKoszulDual.constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (MaoLuKoszulDual.constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) P)
    (j : MaoLuExactModels.ordinaryUnderlying P⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated ℚ 3))).obj L)
    (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated ℚ 3))).obj L⟶MaoLuExactModels.ordinaryUnderlying P)
    (hjs : j≫s=𝟙 (MaoLuExactModels.ordinaryUnderlying P)) :=
  truncated3_finite_retract_tilting_DG_normal_form P hP L rank b hfinite j s hjs

def rational_null_nilpotent2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 4) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := ℚ)).toRingHom)) (f : End L) (hf : Homotopy f 0) :=
  nullHomotopy_nilpotent L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := ℚ)).toRingHom) hmin 4 (constant4_kernel_fourth ℚ) f hf

def rational_homotopy_idempotent2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 4) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := ℚ)).toRingHom)) (e : End ((HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4)) (ComplexShape.up ℤ)).obj L)) (he : e≫e=e) :=
  truncated4_strict_idempotent_lift ℚ L rank b hmin e he

def rational_derived_idempotent2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 4) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := ℚ)).toRingHom)) (hfinite : Set.Finite (Function.support rank))
    (e : End ((DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated ℚ 4))).obj L)) (he : e≫e=e) :=
  derived_strict_idempotent_lift L rank b hfinite (RingHom.ker (MaoLuInvariants.constant4 (k := ℚ)).toRingHom) hmin 4 (constant4_kernel_fourth ℚ) e he

def rational_homotopy_retract2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 4) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : HomotopyCategory (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4)) (ComplexShape.up ℤ))
    (j : X⟶(HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4)) (ComplexShape.up ℤ)).obj L) (s : (HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4)) (ComplexShape.up ℤ)).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated4_homotopy_retract_model ℚ L rank b hfinite X j s hjs

def rational_derived_retract2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 4) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4)))
    (j : X⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated ℚ 4))).obj L) (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated ℚ 4))).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated4_derived_retract_model ℚ L rank b hfinite X j s hjs

def rational_tilting_retract2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℚ 4) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (P : MaoLuBimod.DerivedBimodule (MaoLuKoszulDual.constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) (MaoLuKoszulDual.constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (MaoLuKoszulDual.constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) P)
    (j : MaoLuExactModels.ordinaryUnderlying P⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated ℚ 4))).obj L)
    (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated ℚ 4))).obj L⟶MaoLuExactModels.ordinaryUnderlying P)
    (hjs : j≫s=𝟙 (MaoLuExactModels.ordinaryUnderlying P)) :=
  truncated4_finite_retract_tilting_DG_normal_form P hP L rank b hfinite j s hjs

def paper_null_nilpotent1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 3) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := K)).toRingHom)) (f : End L) (hf : Homotopy f 0) :=
  nullHomotopy_nilpotent L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := K)).toRingHom) hmin 3 (constant3_kernel_cube K) f hf

def paper_homotopy_idempotent1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 3) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := K)).toRingHom)) (e : End ((HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated K 3)) (ComplexShape.up ℤ)).obj L)) (he : e≫e=e) :=
  truncated3_strict_idempotent_lift K L rank b hmin e he

def paper_derived_idempotent1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 3) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := K)).toRingHom)) (hfinite : Set.Finite (Function.support rank))
    (e : End ((DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated K 3))).obj L)) (he : e≫e=e) :=
  derived_strict_idempotent_lift L rank b hfinite (RingHom.ker (MaoLuInvariants.constant3 (k := K)).toRingHom) hmin 3 (constant3_kernel_cube K) e he

def paper_homotopy_retract1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 3) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : HomotopyCategory (ModuleCat.{0} (MaoLuExt.Truncated K 3)) (ComplexShape.up ℤ))
    (j : X⟶(HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated K 3)) (ComplexShape.up ℤ)).obj L) (s : (HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated K 3)) (ComplexShape.up ℤ)).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated3_homotopy_retract_model K L rank b hfinite X j s hjs

def paper_derived_retract1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 3) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated K 3)))
    (j : X⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated K 3))).obj L) (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated K 3))).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated3_derived_retract_model K L rank b hfinite X j s hjs

def paper_tilting_retract1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 3) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (P : MaoLuBimod.DerivedBimodule (MaoLuKoszulDual.constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) (MaoLuKoszulDual.constantAlgebra (R := K) (MaoLuExt.Truncated K 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (MaoLuKoszulDual.constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) P)
    (j : MaoLuExactModels.ordinaryUnderlying P⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated K 3))).obj L)
    (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated K 3))).obj L⟶MaoLuExactModels.ordinaryUnderlying P)
    (hjs : j≫s=𝟙 (MaoLuExactModels.ordinaryUnderlying P)) :=
  truncated3_finite_retract_tilting_DG_normal_form P hP L rank b hfinite j s hjs

def paper_null_nilpotent2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 4) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := K)).toRingHom)) (f : End L) (hf : Homotopy f 0) :=
  nullHomotopy_nilpotent L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := K)).toRingHom) hmin 4 (constant4_kernel_fourth K) f hf

def paper_homotopy_idempotent2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 4) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := K)).toRingHom)) (e : End ((HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated K 4)) (ComplexShape.up ℤ)).obj L)) (he : e≫e=e) :=
  truncated4_strict_idempotent_lift K L rank b hmin e he

def paper_derived_idempotent2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 4) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := K)).toRingHom)) (hfinite : Set.Finite (Function.support rank))
    (e : End ((DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated K 4))).obj L)) (he : e≫e=e) :=
  derived_strict_idempotent_lift L rank b hfinite (RingHom.ker (MaoLuInvariants.constant4 (k := K)).toRingHom) hmin 4 (constant4_kernel_fourth K) e he

def paper_homotopy_retract2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 4) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : HomotopyCategory (ModuleCat.{0} (MaoLuExt.Truncated K 4)) (ComplexShape.up ℤ))
    (j : X⟶(HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated K 4)) (ComplexShape.up ℤ)).obj L) (s : (HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated K 4)) (ComplexShape.up ℤ)).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated4_homotopy_retract_model K L rank b hfinite X j s hjs

def paper_derived_retract2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 4) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated K 4)))
    (j : X⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated K 4))).obj L) (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated K 4))).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated4_derived_retract_model K L rank b hfinite X j s hjs

def paper_tilting_retract2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated K 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated K 4) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (P : MaoLuBimod.DerivedBimodule (MaoLuKoszulDual.constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) (MaoLuKoszulDual.constantAlgebra (R := K) (MaoLuExt.Truncated K 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (MaoLuKoszulDual.constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) P)
    (j : MaoLuExactModels.ordinaryUnderlying P⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated K 4))).obj L)
    (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated K 4))).obj L⟶MaoLuExactModels.ordinaryUnderlying P)
    (hjs : j≫s=𝟙 (MaoLuExactModels.ordinaryUnderlying P)) :=
  truncated4_finite_retract_tilting_DG_normal_form P hP L rank b hfinite j s hjs

def characteristic2_null_nilpotent1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 3) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := (ZMod 2))).toRingHom)) (f : End L) (hf : Homotopy f 0) :=
  nullHomotopy_nilpotent L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := (ZMod 2))).toRingHom) hmin 3 (constant3_kernel_cube (ZMod 2)) f hf

def characteristic2_homotopy_idempotent1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 3) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := (ZMod 2))).toRingHom)) (e : End ((HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3)) (ComplexShape.up ℤ)).obj L)) (he : e≫e=e) :=
  truncated3_strict_idempotent_lift (ZMod 2) L rank b hmin e he

def characteristic2_derived_idempotent1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 3) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant3 (k := (ZMod 2))).toRingHom)) (hfinite : Set.Finite (Function.support rank))
    (e : End ((DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3))).obj L)) (he : e≫e=e) :=
  derived_strict_idempotent_lift L rank b hfinite (RingHom.ker (MaoLuInvariants.constant3 (k := (ZMod 2))).toRingHom) hmin 3 (constant3_kernel_cube (ZMod 2)) e he

def characteristic2_homotopy_retract1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 3) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : HomotopyCategory (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3)) (ComplexShape.up ℤ))
    (j : X⟶(HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3)) (ComplexShape.up ℤ)).obj L) (s : (HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3)) (ComplexShape.up ℤ)).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated3_homotopy_retract_model (ZMod 2) L rank b hfinite X j s hjs

def characteristic2_derived_retract1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 3) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3)))
    (j : X⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3))).obj L) (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3))).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated3_derived_retract_model (ZMod 2) L rank b hfinite X j s hjs

def characteristic2_tilting_retract1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 3) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (P : MaoLuBimod.DerivedBimodule (MaoLuKoszulDual.constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) (MaoLuKoszulDual.constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (MaoLuKoszulDual.constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) P)
    (j : MaoLuExactModels.ordinaryUnderlying P⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3))).obj L)
    (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3))).obj L⟶MaoLuExactModels.ordinaryUnderlying P)
    (hjs : j≫s=𝟙 (MaoLuExactModels.ordinaryUnderlying P)) :=
  truncated3_finite_retract_tilting_DG_normal_form P hP L rank b hfinite j s hjs

def characteristic2_null_nilpotent2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 4) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := (ZMod 2))).toRingHom)) (f : End L) (hf : Homotopy f 0) :=
  nullHomotopy_nilpotent L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := (ZMod 2))).toRingHom) hmin 4 (constant4_kernel_fourth (ZMod 2)) f hf

def characteristic2_homotopy_idempotent2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 4) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := (ZMod 2))).toRingHom)) (e : End ((HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4)) (ComplexShape.up ℤ)).obj L)) (he : e≫e=e) :=
  truncated4_strict_idempotent_lift (ZMod 2) L rank b hmin e he

def characteristic2_derived_idempotent2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 4) (L.X i))
    (hmin : MaoLuLocalTilting.IsMinimalOverIdeal L rank b (RingHom.ker (MaoLuInvariants.constant4 (k := (ZMod 2))).toRingHom)) (hfinite : Set.Finite (Function.support rank))
    (e : End ((DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4))).obj L)) (he : e≫e=e) :=
  derived_strict_idempotent_lift L rank b hfinite (RingHom.ker (MaoLuInvariants.constant4 (k := (ZMod 2))).toRingHom) hmin 4 (constant4_kernel_fourth (ZMod 2)) e he

def characteristic2_homotopy_retract2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 4) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : HomotopyCategory (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4)) (ComplexShape.up ℤ))
    (j : X⟶(HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4)) (ComplexShape.up ℤ)).obj L) (s : (HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4)) (ComplexShape.up ℤ)).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated4_homotopy_retract_model (ZMod 2) L rank b hfinite X j s hjs

def characteristic2_derived_retract2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 4) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4)))
    (j : X⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4))).obj L) (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4))).obj L⟶X) (hjs : j≫s=𝟙 X) :=
  truncated4_derived_retract_model (ZMod 2) L rank b hfinite X j s hjs

def characteristic2_tilting_retract2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated (ZMod 2) 4) (L.X i))
    (hfinite : Set.Finite (Function.support rank))
    (P : MaoLuBimod.DerivedBimodule (MaoLuKoszulDual.constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) (MaoLuKoszulDual.constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (MaoLuKoszulDual.constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) P)
    (j : MaoLuExactModels.ordinaryUnderlying P⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4))).obj L)
    (s : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4))).obj L⟶MaoLuExactModels.ordinaryUnderlying P)
    (hjs : j≫s=𝟙 (MaoLuExactModels.ordinaryUnderlying P)) :=
  truncated4_finite_retract_tilting_DG_normal_form P hP L rank b hfinite j s hjs

def integer_derivedEnd1 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℤ 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℤ 3) (L.X i)) (hfinite : Set.Finite (Function.support rank)) :=
  boundedFree_derivedEnd_surjective L rank b hfinite

def integer_derivedEnd2 (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated ℤ 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated ℤ 4) (L.X i)) (hfinite : Set.Finite (Function.support rank)) :=
  boundedFree_derivedEnd_surjective L rank b hfinite

end
end MaoLuRetracts.Examples

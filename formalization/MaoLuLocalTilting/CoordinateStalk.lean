import MaoLuLocalTilting.MinimalNormalForm
import MaoLuLocalTilting.StalkSelfHom

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
variable (S : Type) [CommRing S]

def coordinateStalkRank (p i : ℤ) : ℕ := if i=p then 1 else 0

def coordinateStalk (p : ℤ) : CochainComplex (ModuleCat.{0} S) ℤ where
  X i := ModuleCat.of S (Fin (coordinateStalkRank p i) → S)
  d _ _ := 0

def coordinateStalkBasis (p i : ℤ) :
    Basis (Fin (coordinateStalkRank p i)) S ((coordinateStalk S p).X i) := Pi.basisFun S _

theorem coordinateStalk_supported (p : ℤ) : SupportedAt (coordinateStalk S p) p := by
  intro i hi
  have hz : coordinateStalkRank p i=0 := if_neg hi
  letI : IsEmpty (Fin (coordinateStalkRank p i)) := by rw [hz]; infer_instance
  letI : Subsingleton (Fin (coordinateStalkRank p i) → S) :=
    ⟨fun f g => funext (fun j => isEmptyElim j)⟩
  change IsZero (ModuleCat.of S (Fin (coordinateStalkRank p i) → S))
  exact ModuleCat.isZero_of_subsingleton _

theorem coordinateStalk_minimal (p : ℤ) (I : Ideal S) :
    IsMinimalOverIdeal (coordinateStalk S p) (coordinateStalkRank p) (coordinateStalkBasis S p) I := by
  intro i j x l
  change basisCoordinate (coordinateStalkBasis S p j) l 0 ∈ I
  simpa only [map_zero] using I.zero_mem

def coordinateStalkComponentIso (p : ℤ) : (coordinateStalk S p).X p ≅ ModuleCat.of S S :=
  rankOneComponentIso (coordinateStalk S p) (coordinateStalkRank p) (coordinateStalkBasis S p) p
    (by simp [coordinateStalkRank])

theorem coordinateStalk_noNegative (p : ℤ) : HasNoNegativeSelfHom (coordinateStalk S p) :=
  supportedAt_hasNoNegativeSelfHom _ p (coordinateStalk_supported S p)

theorem coordinateStalk_commutativeEnd (p : ℤ) : HasCommutativeHomotopyEnd (coordinateStalk S p) :=
  supportedAt_commutativeEnd _ p (coordinateStalk_supported S p) (coordinateStalkComponentIso S p)

theorem coordinateStalk_lower (p i : ℤ) (hi : i < p) : IsZero ((coordinateStalk S p).X i) :=
  coordinateStalk_supported S p i (by omega)

theorem coordinateStalk_upper (p i : ℤ) (hi : p < i) : IsZero ((coordinateStalk S p).X i) :=
  coordinateStalk_supported S p i (by omega)

def coordinateStalkIndex (p : ℤ) : Fin (coordinateStalkRank p p) := ⟨0,by simp [coordinateStalkRank]⟩

theorem coordinateStalk_finite (p : ℤ) : Set.Finite (Function.support (coordinateStalkRank p)) := by
  apply (Set.finite_singleton p).subset
  intro i hi
  by_contra he
  exact hi (show coordinateStalkRank p i=0 from if_neg he)

theorem coordinateStalk_not_isZero [Nontrivial S] (p : ℤ) : ¬IsZero (coordinateStalk S p) := by
  intro hz
  have he := congrArg (fun f : coordinateStalk S p⟶coordinateStalk S p =>
    f.f p (fun _ => (1:S)) (coordinateStalkIndex p)) (hz.eq_of_src (𝟙 _) 0)
  change (1:S)=0 at he
  exact one_ne_zero he

end
end MaoLuLocalTilting

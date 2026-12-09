import MaoLuRetracts.BoundedProjectives
import MaoLuRetracts.ExtendNullHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.Basic

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {C : Type*} [Category C] [Abelian C]

def boundedNullHomotopy (K N : CochainComplex C ℤ) [∀ i : ℤ, Projective (K.X i)]
    (p : ℤ) (hK : ∀ i : ℤ, p < i → IsZero (K.X i))
    (hN : ∀ i : ℤ, N.ExactAt i) (f : K⟶N) : Homotopy f 0 :=
  nullHomotopyOfRestricted p f hK (boundedRestrictedNullHomotopy K N p hK hN f)

def HomotopyProjective (P : HomotopyCategory C (ComplexShape.up ℤ)) : Prop :=
  ∀ N : HomotopyCategory C (ComplexShape.up ℤ), HomotopyCategory.subcategoryAcyclic C N →
    Subsingleton (P⟶N)

theorem bounded_homotopy_projective (K : CochainComplex C ℤ) [∀ i : ℤ, Projective (K.X i)]
    (p : ℤ) (hK : ∀ i : ℤ, p < i → IsZero (K.X i)) :
    HomotopyProjective ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) := by
  intro N hN
  obtain ⟨N,rfl⟩ := HomotopyCategory.quotient_obj_surjective N
  apply subsingleton_of_forall_eq 0
  intro f
  obtain ⟨f,rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective f
  have hn := (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt N).mp hN
  exact (HomotopyCategory.eq_of_homotopy f 0 (boundedNullHomotopy K N p hK hn f)).trans
    (CategoryTheory.Functor.map_zero _ _ _)

end
end MaoLuRetracts

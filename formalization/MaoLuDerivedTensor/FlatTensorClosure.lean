import MaoLuDerivedTensor.BimoduleTensor

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem tensor_left_kFlat {A B C : DGAlgebra.Algebra R} (P : Bimod A B) (Q : Bimod B C)
    (hP : IsBimoduleKFlat P) (hQ : IsBimoduleKFlat Q) :
    IsKFlat ((MaoLuBimod.forgetRightAction A C).obj (P.tensorBimod Q)) := by
  intro M hM
  change (M.tensorBimod (P.tensorBimod Q)).X.Acyclic
  let e := (Bimod.forget (baseAlgebra R)).mapIso (Bimod.associatorBimod M P Q)
  apply complexAcyclic_of_iso e.symm
  exact hQ.1 (forgetLeftActionObj (M.tensorBimod P)) (hP.1 M hM)

theorem tensor_right_kFlat {A B C : DGAlgebra.Algebra R} (P : Bimod A B) (Q : Bimod B C)
    (hP : IsBimoduleKFlat P) (hQ : IsBimoduleKFlat Q) :
    IsRightKFlat (forgetLeftActionObj (P.tensorBimod Q)) := by
  intro N hN
  let L := InternalModule.toBimodObj C N
  change ((P.tensorBimod Q).tensorBimod L).X.Acyclic
  let e := (Bimod.forget A).mapIso (Bimod.associatorBimod P Q L)
  apply complexAcyclic_of_iso e
  exact hP.2 ((MaoLuBimod.forgetRightAction B (baseAlgebra R)).obj (Q.tensorBimod L)) (hQ.2 N hN)

theorem tensor_kFlat {A B C : DGAlgebra.Algebra R} (P : Bimod A B) (Q : Bimod B C)
    (hP : IsBimoduleKFlat P) (hQ : IsBimoduleKFlat Q) : IsBimoduleKFlat (P.tensorBimod Q) :=
  ⟨tensor_left_kFlat P Q hP hQ,tensor_right_kFlat P Q hP hQ⟩

theorem regular_bimodule_kFlat (A : DGAlgebra.Algebra R) : IsBimoduleKFlat (Bimod.regular A) :=
  ⟨isKFlat_regularModule A,isRightKFlat_rightRegularModule A⟩

end
end MaoLuDerivedTensor

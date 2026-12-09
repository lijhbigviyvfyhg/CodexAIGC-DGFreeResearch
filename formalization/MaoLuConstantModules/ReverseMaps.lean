import MaoLuConstantModules.ToOrdinary

namespace MaoLuConstantModules
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem scalarLinear_base_smul (M : LeftModule (constantAlgebra (R := R) S))
    (q : ℤ) (r : R) (s : S) (m : M.X.X q) :
    scalarLinear M q (r • s) m=r • scalarLinear M q s m := by
  have he : scalarElement (R := R) (r • s)=r • scalarElement s := rfl
  change homogeneousAction M 0 q q (zero_add q) (scalarElement (r • s)) m = _
  rw [he,map_smul,LinearMap.smul_apply]
  rfl

theorem scalarLinear_algebraMap (M : LeftModule (constantAlgebra (R := R) S))
    (q : ℤ) (r : R) (m : M.X.X q) :
    scalarLinear M q (algebraMap R S r) m=r • m := by
  have he : algebraMap R S r=r • (1 : S) := by rw [Algebra.smul_def,mul_one]
  rw [he,scalarLinear_base_smul,scalarLinear_one]

def cochainOfOrdinaryMap {M N : LeftModule (constantAlgebra (R := R) S)}
    (h : ordinaryComplex M ⟶ ordinaryComplex N) : M.X ⟶ N.X where
  f q := ModuleCat.ofHom {
    toFun := h.f q
    map_add' := (h.f q).hom.map_add
    map_smul' r m := by
      have he := (h.f q).hom.map_smul (algebraMap R S r) m
      change h.f q (scalarLinear M q (algebraMap R S r) m)=
        scalarLinear N q (algebraMap R S r) (h.f q m) at he
      rw [scalarLinear_algebraMap,scalarLinear_algebraMap] at he
      exact he }
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact congrArg (fun z => z m) (h.comm p q)

theorem cochainOfOrdinaryMap_isModHom {M N : LeftModule (constantAlgebra (R := R) S)}
    (h : ordinaryComplex M ⟶ ordinaryComplex N) :
    IsMod_Hom (constantAlgebra (R := R) S).X (cochainOfOrdinaryMap h) := by
  apply (isModHom_iff_actionComponent (M := M) (N := N) _).2
  intro i j q hij
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a m
  by_cases hi : i=0
  · subst i
    have hq : q=j := by omega
    cases hq
    have he := (h.f j).hom.map_smul a.val m
    exact he
  · have ha : a=0 := zeroPiece_eq_zero S i hi a
    subst a
    simp

def moduleMapOfOrdinary {M N : LeftModule (constantAlgebra (R := R) S)}
    (h : ordinaryComplex M ⟶ ordinaryComplex N) : M ⟶ N := by
  letI := cochainOfOrdinaryMap_isModHom h
  exact ⟨cochainOfOrdinaryMap h⟩

instance toOrdinary_faithful : (toOrdinary (R := R) (S := S)).Faithful where
  map_injective {M N} f g h := by
    apply Mod_.hom_ext
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact congrArg (fun z => z.f q m) h

instance toOrdinary_full : (toOrdinary (R := R) (S := S)).Full where
  map_surjective {M N} h := by
    refine ⟨moduleMapOfOrdinary h, ?_⟩
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl

end
end MaoLuConstantModules

import MaoLuTensorSupport.ModuleLTensorFlatMap

universe u v
open CategoryTheory CategoryTheory.Functor HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem isRightKFlat_of_iso {M M' : RightModule A} (e : M ≅ M') (hM' : IsRightKFlat M') :
    IsRightKFlat M := fun N hN =>
  complexAcyclic_of_iso (((relativeTensorFunctor A).flip.obj N).mapIso e) (hM' N hN)

theorem isKFlat_of_iso {N N' : LeftModule A} (e : N ≅ N') (hN' : IsKFlat N') : IsKFlat N :=
  fun M hM => complexAcyclic_of_iso ((relativeTensorCovariant M).mapIso e) (hN' M hM)

theorem relativeTensorUncurry_map {M M' : RightModule A} {N N' : LeftModule A}
    (f : M ⟶ M') (g : N ⟶ N') :
    (Functor.uncurry.obj (relativeTensorFunctor A)).map ((f, g) : (M, N) ⟶ (M', N')) =
      relativeTensorMap f g := by
  change relativeTensorMap f (𝟙 N) ≫ relativeTensorMap (𝟙 M') g = _
  rw [← relativeTensorMap_comp, Category.comp_id, Category.id_comp]

variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

theorem relativeTensorMap_quasiIso_of_model {M M' : RightModule A} {N N' : LeftModule A}
    (f : M ⟶ M') (g : N ⟶ N')
    (h : IsIso ((relativeTensorToDerived A).map
      (((toModuleHomotopy (oppositeAlgebra A)).map ((rightModuleToOpposite A).map f),
        (toModuleHomotopy A).map g) :
        (((toModuleHomotopy (oppositeAlgebra A)).obj ((rightModuleToOpposite A).obj M)),
          ((toModuleHomotopy A).obj N)) ⟶
        (((toModuleHomotopy (oppositeAlgebra A)).obj ((rightModuleToOpposite A).obj M')),
          ((toModuleHomotopy A).obj N'))))) : QuasiIso (relativeTensorMap f g) := by
  let Q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  let L := DerivedCategory.Qh (C := ModuleCat R)
  let T := Functor.uncurry.obj (relativeTensorFunctor A)
  let e := isoWhiskerRight (relativeTensorRightModelIso A) (Q ⋙ L)
  have hmodel : IsIso ((T ⋙ Q ⋙ L).map ((f, g) : (M, N) ⟶ (M', N'))) := by
    apply (NatIso.isIso_map_iff e ((f, g) : (M, N) ⟶ (M', N'))).2
    change IsIso (L.map (Q.map (T.map
      ((((rightModuleOppositeEquivalence A).inverse.map ((rightModuleToOpposite A).map f)), g) :
        (((rightModuleOppositeEquivalence A).inverse.obj ((rightModuleToOpposite A).obj M)), N) ⟶
        (((rightModuleOppositeEquivalence A).inverse.obj ((rightModuleToOpposite A).obj M')), N')))))
    rw [relativeTensorUncurry_map]
    change IsIso (L.map
      (Q.map (relativeTensorMap ((rightModuleOppositeEquivalence A).inverse.map
        ((rightModuleToOpposite A).map f)) (𝟙 N)) ≫
       Q.map (relativeTensorMap (𝟙 _) g))) at h
    rw [← Functor.map_comp, ← relativeTensorMap_comp, Category.comp_id, Category.id_comp] at h
    exact h
  apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1
  apply (DerivedCategory.isIso_Qh_map_iff _).1
  change IsIso (L.map (Q.map (relativeTensorMap f g)))
  change IsIso (L.map (Q.map (T.map ((f, g) : (M, N) ⟶ (M', N'))))) at hmodel
  rw [relativeTensorUncurry_map] at hmodel
  exact hmodel

theorem relativeTensorMap_quasiIso_of_left_flat {M M' : RightModule A} {N N' : LeftModule A}
    (f : M ⟶ M') (g : N ⟶ N') (hf : QuasiIso f.hom) (hg : IsQuasiIso g)
    (hN : IsKFlat N) (hN' : IsKFlat N') : QuasiIso (relativeTensorMap f g) := by
  apply relativeTensorMap_quasiIso_of_model f g
  exact relativeTensorToDerived_map_isIso_of_left_flat A _ _
    ((toModuleHomotopy_mem_quasiIso_iff (oppositeAlgebra A) _).2 hf)
    ((toModuleHomotopy_mem_quasiIso_iff A g).2 hg)
    ((isKFlat_iff N).1 hN) ((isKFlat_iff N').1 hN')

theorem relativeTensorMap_quasiIso_of_right_flat {M M' : RightModule A} {N N' : LeftModule A}
    (f : M ⟶ M') (g : N ⟶ N') (hf : QuasiIso f.hom) (hg : IsQuasiIso g)
    (hM : IsRightKFlat M) (hM' : IsRightKFlat M') : QuasiIso (relativeTensorMap f g) := by
  apply relativeTensorMap_quasiIso_of_model f g
  exact relativeTensorToDerived_map_isIso_of_right_flat A _ _
    ((toModuleHomotopy_mem_quasiIso_iff (oppositeAlgebra A) _).2 hf)
    ((toModuleHomotopy_mem_quasiIso_iff A g).2 hg)
    (isRightKFlat_of_iso ((rightModuleOppositeEquivalence A).unitIso.app M).symm hM)
    (isRightKFlat_of_iso ((rightModuleOppositeEquivalence A).unitIso.app M').symm hM')

end DGAlgebra

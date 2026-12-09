import DGAlgebra.ModulePretriangulated
import DGAlgebra.ModuleConeOctahedron

/-! The octahedral property for the homotopy category of arbitrary DG modules. -/

universe u

open CategoryTheory CategoryTheory.Pretriangulated

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

set_option maxHeartbeats 1200000 in
instance moduleHomotopyIsTriangulated : IsTriangulated (ModuleHomotopyCategory A) :=
  IsTriangulated.mk' (by
    rintro ⟨M : LeftModule A⟩ ⟨N : LeftModule A⟩ ⟨P : LeftModule A⟩ f' g'
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f'
    obtain ⟨g, rfl⟩ := (toModuleHomotopy A).map_surjective g'
    refine ⟨_, _, _, _, _, _, _, _, Iso.refl _, Iso.refl _, Iso.refl _,
      by simp [moduleStandardTriangle], by simp [moduleStandardTriangle],
      _, _, moduleStandardTriangle_distinguished f,
      _, _, moduleStandardTriangle_distinguished g,
      _, _, moduleStandardTriangle_distinguished (f ≫ g), ⟨?_⟩⟩
    let α := moduleStandardTriangleMap f (f ≫ g) (𝟙 M) g (by simp)
    let β := moduleStandardTriangleMap (f ≫ g) g f (𝟙 P) (by simp)
    refine Triangulated.Octahedron.mk ((toModuleHomotopy A).map α.hom₃)
      ((toModuleHomotopy A).map β.hom₃) ?_ ?_ ?_ ?_ ?_
    · exact ((toModuleHomotopy A).mapTriangle.map α).comm₂
    · exact ((toModuleHomotopy A).mapTriangle.map α).comm₃.symm.trans (by
        change ((toModuleHomotopy A).map (moduleConeProj f) ≫
          ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app M) ≫
            (shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map
              ((toModuleHomotopy A).map (𝟙 M)) = _
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact Category.comp_id _)
    · exact ((toModuleHomotopy A).mapTriangle.map β).comm₂.trans (by
        change (toModuleHomotopy A).map (𝟙 P) ≫
          (toModuleHomotopy A).map (moduleConeInr g) = _
        rw [CategoryTheory.Functor.map_id]
        exact Category.id_comp _)
    · exact ((toModuleHomotopy A).mapTriangle.map β).comm₃
    · refine moduleDistinguished_isomorphic (homotopyConeCompTriangle_distinguished f g) ?_
      refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
      · dsimp [α, homotopyConeCompTriangle, moduleConeCompTriangle, moduleConeCompFirst]
        simp
        rfl
      · dsimp [β, homotopyConeCompTriangle, moduleConeCompTriangle, moduleConeCompSecond]
        simp
        rfl
      · dsimp [homotopyConeCompTriangle, moduleConeCompTriangle]
        simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
        rw [Functor.map_comp]
        simp only [Category.assoc]
        change (toModuleHomotopy A).map (moduleConeProj g) ≫
          ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app N ≫
            ((toModuleHomotopy A).map (moduleConeInr f))⟦(1 : ℤ)⟧' =
          (toModuleHomotopy A).map (moduleConeProj g) ≫
            (toModuleHomotopy A).map ((moduleConeInr f)⟦(1 : ℤ)⟧') ≫
              ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app (moduleCone f)
        exact congrArg (fun k => (toModuleHomotopy A).map (moduleConeProj g) ≫ k)
          (Functor.commShiftIso_hom_naturality (toModuleHomotopy A)
            (moduleConeInr f) (1 : ℤ)).symm
  )

end DGAlgebra

import MaoLuTensorAction.Support.BimoduleHomotopyHom
import MaoLuScalarSupport.ModuleRestrictionTriangulated
import MaoLuScalarSupport.AdjunctionAdditive

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

theorem ModuleHomotopic.bimoduleTensor (p : Bimod B A) {M N : LeftModule A} {f g : M ⟶ N}
    (h : ModuleHomotopic f g) :
    ModuleHomotopic ((bimoduleTensorModuleFunctor p).map f) ((bimoduleTensorModuleFunctor p).map g) := by
  let t := (bimoduleHomotopyHomLinearEquiv p N ((bimoduleTensorModuleFunctor p).obj N)).symm
    (𝟙 ((toModuleHomotopy B).obj ((bimoduleTensorModuleFunctor p).obj N)))
  have he := congrArg
    (fun k : (toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj N =>
      bimoduleHomotopyHomLinearEquiv p M ((bimoduleTensorModuleFunctor p).obj N) (k ≫ t))
    ((toModuleHomotopy_map_eq_iff A f g).2 h)
  change bimoduleHomotopyHomLinearEquiv p M ((bimoduleTensorModuleFunctor p).obj N)
      ((toModuleHomotopy A).map f ≫ t) =
    bimoduleHomotopyHomLinearEquiv p M ((bimoduleTensorModuleFunctor p).obj N)
      ((toModuleHomotopy A).map g ≫ t) at he
  rw [bimoduleHomotopyHomLinearEquiv_precomp, bimoduleHomotopyHomLinearEquiv_precomp] at he
  dsimp only [t] at he
  simp only [LinearEquiv.apply_symm_apply, Category.comp_id] at he
  exact (toModuleHomotopy_map_eq_iff B _ _).1 he

def bimoduleTensorHomotopy (p : Bimod B A) : ModuleHomotopyCategory A ⥤ ModuleHomotopyCategory B :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation A) (bimoduleTensorModuleFunctor p ⋙ toModuleHomotopy B)
    (fun _ _ _ _ h => (toModuleHomotopy_map_eq_iff B _ _).2 (h.bimoduleTensor p))

def bimoduleTensorHomotopyFactors (p : Bimod B A) :
    toModuleHomotopy A ⋙ bimoduleTensorHomotopy p ≅ bimoduleTensorModuleFunctor p ⋙ toModuleHomotopy B :=
  CategoryTheory.Quotient.lift.isLift _ _ _

theorem ModuleHomotopic.bimoduleHom (p : Bimod B A) {N N' : LeftModule B} {f g : N ⟶ N'}
    (h : ModuleHomotopic f g) :
    ModuleHomotopic ((bimoduleHomModuleFunctor p).map f) ((bimoduleHomModuleFunctor p).map g) := by
  apply (toModuleHomotopy_map_eq_iff A _ _).1
  apply (bimoduleHomotopyHomLinearEquiv p ((bimoduleHomModuleFunctor p).obj N) N').injective
  have hf := bimoduleHomotopyHomLinearEquiv_postcomp p ((bimoduleHomModuleFunctor p).obj N) f
    (𝟙 ((toModuleHomotopy A).obj ((bimoduleHomModuleFunctor p).obj N)))
  have hg := bimoduleHomotopyHomLinearEquiv_postcomp p ((bimoduleHomModuleFunctor p).obj N) g
    (𝟙 ((toModuleHomotopy A).obj ((bimoduleHomModuleFunctor p).obj N)))
  simp only [Category.id_comp] at hf hg
  rw [hf, hg, (toModuleHomotopy_map_eq_iff B f g).2 h]

def bimoduleHomHomotopy (p : Bimod B A) : ModuleHomotopyCategory B ⥤ ModuleHomotopyCategory A :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation B) (bimoduleHomModuleFunctor p ⋙ toModuleHomotopy A)
    (fun _ _ _ _ h => (toModuleHomotopy_map_eq_iff A _ _).2 (h.bimoduleHom p))

def bimoduleHomHomotopyFactors (p : Bimod B A) :
    toModuleHomotopy B ⋙ bimoduleHomHomotopy p ≅ bimoduleHomModuleFunctor p ⋙ toModuleHomotopy A :=
  CategoryTheory.Quotient.lift.isLift _ _ _

def bimoduleTensorHomotopyAdjunction (p : Bimod B A) : bimoduleTensorHomotopy p ⊣ bimoduleHomHomotopy p :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun M N => (bimoduleHomotopyHomLinearEquiv p M.as N.as).symm.toEquiv
    homEquiv_naturality_left_symm := by
      rintro ⟨M'⟩ ⟨M⟩ ⟨N⟩ f g
      obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
      exact bimoduleHomotopyHomLinearEquiv_precomp p f N g
    homEquiv_naturality_right := by
      rintro ⟨M⟩ ⟨N⟩ ⟨N'⟩ f g
      obtain ⟨g, rfl⟩ := (toModuleHomotopy B).map_surjective g
      change (bimoduleHomotopyHomLinearEquiv p M N').symm (f ≫ (toModuleHomotopy B).map g) =
        (bimoduleHomotopyHomLinearEquiv p M N).symm f ≫
          (toModuleHomotopy A).map ((bimoduleHomModuleFunctor p).map g)
      apply (bimoduleHomotopyHomLinearEquiv p M N').injective
      rw [LinearEquiv.apply_symm_apply, bimoduleHomotopyHomLinearEquiv_postcomp,
        LinearEquiv.apply_symm_apply] }

instance bimoduleHomHomotopy_additive (p : Bimod B A) : (bimoduleHomHomotopy p).Additive where
  map_add := by
    rintro ⟨M⟩ ⟨N⟩ f g
    obtain ⟨f, rfl⟩ := (toModuleHomotopy B).map_surjective f
    obtain ⟨g, rfl⟩ := (toModuleHomotopy B).map_surjective g
    rw [← Functor.map_add]
    change (toModuleHomotopy A).map ((bimoduleHomModuleFunctor p).map (f + g)) = _
    rw [(bimoduleHomModuleFunctor p).map_add, (toModuleHomotopy A).map_add]
    rfl

instance bimoduleHomHomotopy_linear (p : Bimod B A) : (bimoduleHomHomotopy p).Linear R where
  map_smul := by
    rintro ⟨M⟩ ⟨N⟩ f r
    obtain ⟨f, rfl⟩ := (toModuleHomotopy B).map_surjective f
    rw [← (toModuleHomotopy B).map_smul]
    change (toModuleHomotopy A).map ((bimoduleHomModuleFunctor p).map (r • f)) = _
    rw [(bimoduleHomModuleFunctor p).map_smul, (toModuleHomotopy A).map_smul]
    rfl

instance bimoduleTensorHomotopy_additive (p : Bimod B A) : (bimoduleTensorHomotopy p).Additive :=
  adjunction_left_additive (bimoduleTensorHomotopyAdjunction p)

instance bimoduleTensorHomotopy_linear (p : Bimod B A) : (bimoduleTensorHomotopy p).Linear R :=
  adjunction_left_linear R (bimoduleTensorHomotopyAdjunction p)

end DGAlgebra

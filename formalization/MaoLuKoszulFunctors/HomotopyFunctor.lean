import MaoLuKoszulFunctors.HomPrecompHomotopy

namespace MaoLuKoszulFunctors
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def homOpContravariant (M : Bimod A B) :
    (LeftModule A)ᵒᵖ ⥤ LeftModule (opposite B) where
  obj P := (homOpGradedAction M P.unop).toModule
  map f := homOpPrecomp M f.unop
  map_id P := by
    apply Mod_.hom_ext
    exact moduleHomPrecomp_id P.unop (leftUnderlying M)
  map_comp f g := by
    apply Mod_.hom_ext
    exact moduleHomPrecomp_comp f.unop g.unop (leftUnderlying M)

def homOpToHomotopy (M : Bimod A B) :
    LeftModule A ⥤ (ModuleHomotopyCategory (opposite B))ᵒᵖ :=
  (homOpContravariant M).rightOp ⋙ (toModuleHomotopy (opposite B)).op

instance homOpContravariant_additive (M : Bimod A B) : (homOpContravariant M).Additive where
  map_add := by
    intro P Q f g
    apply Mod_.hom_ext
    ext n z
    apply Subtype.ext
    change (Cochain.ofHom (f.unop + g.unop).hom).comp z.val (zero_add n) = _
    rw [leftModule_add_hom,Cochain.ofHom_add,Cochain.add_comp]
    rfl

instance homOpContravariant_linear (M : Bimod A B) : (homOpContravariant M).Linear R where
  map_smul f r := by
    apply Mod_.hom_ext
    ext n z
    apply Subtype.ext
    change (Cochain.ofHom (r • f.unop).hom).comp z.val (zero_add n) = _
    rw [leftModule_smul_hom,cochain_ofHom_smul,Cochain.smul_comp]
    rfl

theorem homOpToHomotopy_respects (M : Bimod A B)
    {P P' : LeftModule A} (f g : P ⟶ P') (h : ModuleHomotopic f g) :
    (homOpToHomotopy M).map f = (homOpToHomotopy M).map g := by
  apply Quiver.Hom.unop_inj
  exact (toModuleHomotopy_map_eq_iff (opposite B) _ _).2
    (homOpPrecomp_moduleHomotopic M h)

def homOpHomotopyFunctor (M : Bimod A B) :
    (ModuleHomotopyCategory A)ᵒᵖ ⥤ ModuleHomotopyCategory (opposite B) :=
  (CategoryTheory.Quotient.lift (moduleHomotopyRelation A) (homOpToHomotopy M)
    (fun _ _ f g h => homOpToHomotopy_respects M f g h)).leftOp

theorem homOpHomotopyFunctor_obj (M : Bimod A B) (P : LeftModule A) :
    (homOpHomotopyFunctor M).obj (Opposite.op ((toModuleHomotopy A).obj P)) =
      (toModuleHomotopy (opposite B)).obj (homOpGradedAction M P).toModule := rfl

theorem homOpHomotopyFunctor_map (M : Bimod A B)
    {P P' : LeftModule A} (f : P' ⟶ P) :
    (homOpHomotopyFunctor M).map ((toModuleHomotopy A).map f).op =
      (toModuleHomotopy (opposite B)).map (homOpPrecomp M f) := rfl

end
end MaoLuKoszulFunctors

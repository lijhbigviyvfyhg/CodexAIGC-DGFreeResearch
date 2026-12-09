import MaoLuDGSupport.ModuleDGFunctor

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A)

instance toFunctor_additive : F.toFunctor.Additive where
  map_add := by
    intro M N f g
    have h : (strictMapToModuleCocycle (f + g)).val =
        (strictMapToModuleCocycle f).val + (strictMapToModuleCocycle g).val := by
      apply Subtype.ext
      change Cochain.ofHom (f + g).hom = Cochain.ofHom f.hom + Cochain.ofHom g.hom
      rw [leftModule_add_hom, Cochain.ofHom_add]
    apply Cochain.ofHom_injective
    calc
      _ = F.map (strictMapToModuleCocycle (f + g)).val := (F.map_ofHom _).symm
      _ = F.map ((strictMapToModuleCocycle f).val + (strictMapToModuleCocycle g).val) :=
        congrArg (F.mapCochain M N 0) h
      _ = F.map (strictMapToModuleCocycle f).val + F.map (strictMapToModuleCocycle g).val :=
        map_add _ _ _
      _ = Cochain.ofHom (F.toFunctor.map f + F.toFunctor.map g) := by
        rw [Cochain.ofHom_add]
        exact congrArg₂ (· + ·) (F.map_ofHom f) (F.map_ofHom g)

instance toFunctor_linear : F.toFunctor.Linear R where
  map_smul f r := by
    have h : (strictMapToModuleCocycle (r • f)).val = r • (strictMapToModuleCocycle f).val := by
      apply Subtype.ext
      change Cochain.ofHom (r • f).hom = r • Cochain.ofHom f.hom
      rw [leftModule_smul_hom, cochain_ofHom_smul]
    apply Cochain.ofHom_injective
    calc
      _ = F.map (strictMapToModuleCocycle (r • f)).val := (F.map_ofHom _).symm
      _ = F.map (r • (strictMapToModuleCocycle f).val) := congrArg (F.mapCochain _ _ 0) h
      _ = r • F.map (strictMapToModuleCocycle f).val := map_smul _ _ _
      _ = Cochain.ofHom (r • F.toFunctor.map f) := by
        rw [cochain_ofHom_smul]
        exact congrArg (r • ·) (F.map_ofHom f)

end DGAlgebra.ModuleDGFunctor

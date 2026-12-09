import MaoLuDGSupport.ModuleDGFunctor

universe u
open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A)

theorem map_identity (M : LeftModule A) :
    F.map (strictMapToModuleCocycle (𝟙 M)).val = Cochain.ofHom (𝟙 (F.toFunctor.obj M)) := by
  exact (F.map_ofHom (𝟙 M)).trans (congrArg Cochain.ofHom (F.toFunctor.map_id M))

theorem cone_inl_fst {M N : LeftModule A} (f : M ⟶ N) :
    (F.map (moduleConeInlCochain f)).comp (F.map (moduleConeFstCochain f))
      (neg_add_cancel 1) = Cochain.ofHom (𝟙 (F.toFunctor.obj M)) := by
  have h : moduleCochainComp (moduleConeInlCochain f) (moduleConeFstCochain f)
      (neg_add_cancel 1) = (strictMapToModuleCocycle (𝟙 M)).val :=
    Subtype.ext (mappingCone.inl_fst f.hom)
  calc
    _ = F.map (moduleCochainComp (moduleConeInlCochain f) (moduleConeFstCochain f)
      (neg_add_cancel 1)) := (F.map_comp _ _ _).symm
    _ = F.map (strictMapToModuleCocycle (𝟙 M)).val := congrArg (F.mapCochain M M 0) h
    _ = _ := F.map_identity M

theorem cone_inl_snd {M N : LeftModule A} (f : M ⟶ N) :
    (F.map (moduleConeInlCochain f)).comp (F.map (moduleConeSndCochain f))
      (add_zero (-1)) = 0 := by
  have h : moduleCochainComp (moduleConeInlCochain f) (moduleConeSndCochain f)
      (add_zero (-1)) = 0 := Subtype.ext (mappingCone.inl_snd f.hom)
  calc
    _ = F.map (moduleCochainComp (moduleConeInlCochain f) (moduleConeSndCochain f)
      (add_zero (-1))) := (F.map_comp _ _ _).symm
    _ = F.map (0 : aLinearCochains M N (-1)) := congrArg (F.mapCochain M N (-1)) h
    _ = _ := map_zero _

theorem cone_inr_fst {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (F.toFunctor.map (moduleConeInr f))).comp
      (F.map (moduleConeFstCochain f)) (zero_add 1) = 0 := by
  have h : moduleCochainComp (strictMapToModuleCocycle (moduleConeInr f)).val
      (moduleConeFstCochain f) (zero_add 1) = 0 := Subtype.ext (mappingCone.inr_fst f.hom)
  calc
    _ = (F.map (strictMapToModuleCocycle (moduleConeInr f)).val).comp
      (F.map (moduleConeFstCochain f)) (zero_add 1) := congrArg
        (fun z => z.comp (F.map (moduleConeFstCochain f)) (zero_add 1)) (F.map_ofHom _).symm
    _ = F.map (moduleCochainComp (strictMapToModuleCocycle (moduleConeInr f)).val
      (moduleConeFstCochain f) (zero_add 1)) := (F.map_comp _ _ _).symm
    _ = F.map (0 : aLinearCochains N M 1) := congrArg (F.mapCochain N M 1) h
    _ = _ := map_zero _

theorem cone_inr_snd {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (F.toFunctor.map (moduleConeInr f))).comp
      (F.map (moduleConeSndCochain f)) (zero_add 0) = Cochain.ofHom (𝟙 (F.toFunctor.obj N)) := by
  have h : moduleCochainComp (strictMapToModuleCocycle (moduleConeInr f)).val
      (moduleConeSndCochain f) (zero_add 0) = (strictMapToModuleCocycle (𝟙 N)).val :=
    Subtype.ext (mappingCone.inr_snd f.hom)
  calc
    _ = (F.map (strictMapToModuleCocycle (moduleConeInr f)).val).comp
      (F.map (moduleConeSndCochain f)) (zero_add 0) := congrArg
        (fun z => z.comp (F.map (moduleConeSndCochain f)) (zero_add 0)) (F.map_ofHom _).symm
    _ = F.map (moduleCochainComp (strictMapToModuleCocycle (moduleConeInr f)).val
      (moduleConeSndCochain f) (zero_add 0)) := (F.map_comp _ _ _).symm
    _ = F.map (strictMapToModuleCocycle (𝟙 N)).val := congrArg (F.mapCochain N N 0) h
    _ = _ := F.map_identity N

theorem cone_identity {M N : LeftModule A} (f : M ⟶ N) :
    (F.map (moduleConeFstCochain f)).comp (F.map (moduleConeInlCochain f)) (add_neg_cancel 1) +
      (F.map (moduleConeSndCochain f)).comp
        (Cochain.ofHom (F.toFunctor.map (moduleConeInr f))) (add_zero 0) =
      Cochain.ofHom (𝟙 (F.toFunctor.obj (moduleCone f))) := by
  have h : moduleCochainComp (moduleConeFstCochain f) (moduleConeInlCochain f) (add_neg_cancel 1) +
      moduleCochainComp (moduleConeSndCochain f) (strictMapToModuleCocycle (moduleConeInr f)).val
        (add_zero 0) = (strictMapToModuleCocycle (𝟙 (moduleCone f))).val :=
    Subtype.ext (mappingCone.id f.hom)
  have he := congrArg (F.mapCochain (moduleCone f) (moduleCone f) 0) h
  simp only [map_add, F.map_comp, F.map_ofHom] at he
  exact he.trans (congrArg Cochain.ofHom (F.toFunctor.map_id (moduleCone f)))

end DGAlgebra.ModuleDGFunctor

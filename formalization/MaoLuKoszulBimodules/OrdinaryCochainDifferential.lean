import MaoLuKoszulBimodules.OrdinaryCochains

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open CochainComplex.HomComplex
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {M N : LeftModule (constantAlgebra (R := k) E)}

theorem ordinaryCochainToBase_delta (n m : ℤ) (h : n+1=m)
    (f : Cochain (ordinaryComplex M) (ordinaryComplex N) n) :
    δ n m (ordinaryCochainToBase f)=ordinaryCochainToBase (δ n m f) := by
  apply Cochain.ext
  intro p q hpq
  rw [δ_v n m h _ p q hpq (q-1) (p+1) rfl rfl]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (congrArg (fun g : (ordinaryComplex M).X p⟶(ordinaryComplex N).X q => g x)
    (δ_v n m h f p q hpq (q-1) (p+1) rfl rfl)).symm

theorem ordinaryCochainToBase_add {n : ℤ}
    (f g : Cochain (ordinaryComplex M) (ordinaryComplex N) n) :
    ordinaryCochainToBase (f+g)=ordinaryCochainToBase f+ordinaryCochainToBase g := by
  apply Cochain.ext
  intro p q hpq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem ordinaryCochainToBase_ofHom (f : M⟶N) :
    ordinaryCochainToBase (Cochain.ofHom (ordinaryMap f))=Cochain.ofHom f.hom := by
  apply Cochain.ext
  intro p q hpq
  have hq : q=p := by omega
  cases hq
  change ModuleCat.ofHom (ordinaryLinearToBase p p ((Cochain.ofHom (ordinaryMap f)).v p p (add_zero p)))=
    (Cochain.ofHom f.hom).v p p (add_zero p)
  rw [Cochain.ofHom_v,Cochain.ofHom_v]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem ordinaryHomotopy_moduleHomotopic {f g : M⟶N}
    (h : Homotopy (ordinaryMap f) (ordinaryMap g)) : ModuleHomotopic f g := by
  let s := Cochain.equivHomotopy (ordinaryMap f) (ordinaryMap g) h
  refine ⟨ordinaryModuleCochain s.val,?_⟩
  have hs := congrArg (ordinaryCochainToBase (M := M) (N := N)) s.property
  rw [ordinaryCochainToBase_add,ordinaryCochainToBase_ofHom,
    ordinaryCochainToBase_ofHom,←ordinaryCochainToBase_delta (-1) 0 (by decide)] at hs
  exact (eq_sub_iff_add_eq).2 hs.symm

end
end MaoLuKoszulBimodules

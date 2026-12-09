import MaoLuLocalTilting

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {S : Type} [CommRing S]
variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (e : K⟶K)

def imageDifferential (i j : ℤ) :
    LinearMap.range (e.f i).hom →ₗ[S] LinearMap.range (e.f j).hom where
  toFun x := ⟨K.d i j x,by
    obtain ⟨y,hy⟩ := x.property
    refine ⟨K.d i j y,?_⟩
    have he := congrArg (fun f : K.X i⟶K.X j => f y) (e.comm i j)
    change K.d i j (e.f i y)=e.f j (K.d i j y) at he
    exact he.symm.trans (congrArg (K.d i j) hy)⟩
  map_add' x y := Subtype.ext ((K.d i j).hom.map_add x y)
  map_smul' s x := Subtype.ext ((K.d i j).hom.map_smul s x)

def imageComplex : CochainComplex (ModuleCat.{0} S) ℤ where
  X i := ModuleCat.of S (LinearMap.range (e.f i).hom)
  d i j := ModuleCat.ofHom (imageDifferential K e i j)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change K.d i j x=0
    rw [K.shape i j hij]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change K.d j k (K.d i j x)=0
    have he := congrArg (fun f : K.X i⟶K.X k => f x) (K.d_comp_d i j k)
    exact he

def imageInclusion : imageComplex K e⟶K where
  f i := ModuleCat.ofHom (LinearMap.range (e.f i).hom).subtype
  comm' _ _ _ := rfl

def imageProjection : K⟶imageComplex K e where
  f i := ModuleCat.ofHom {
    toFun := fun x => ⟨e.f i x,LinearMap.mem_range_self _ x⟩
    map_add' x y := Subtype.ext ((e.f i).hom.map_add x y)
    map_smul' s x := Subtype.ext ((e.f i).hom.map_smul s x) }
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : K.X i⟶K.X j => f x) (e.comm i j)

theorem imageProjection_inclusion : imageProjection K e ≫ imageInclusion K e=e := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  rfl

theorem imageInclusion_projection (he : e≫e=e) : imageInclusion K e ≫ imageProjection K e=𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change e.f i x.val=x.val
  obtain ⟨y,hy⟩ := x.property
  have hi := congrArg (fun f : K⟶K => f.f i y) he
  change e.f i (e.f i y)=e.f i y at hi
  exact (congrArg (e.f i) hy).symm.trans (hi.trans hy)

def imageHomotopyEquiv (he : e≫e=e) (h : Homotopy e (𝟙 K)) : HomotopyEquiv K (imageComplex K e) where
  hom := imageProjection K e
  inv := imageInclusion K e
  homotopyHomInvId := by simpa only [imageProjection_inclusion] using h
  homotopyInvHomId := Homotopy.ofEq (imageInclusion_projection K e he)

end
end MaoLuMinimalization

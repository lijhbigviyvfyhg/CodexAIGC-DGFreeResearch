import MaoLuScalar.RestrictionTensor

namespace MaoLuScalar
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem extensionUnit_naturality (f : A ⟶ B) {M N : LeftModule A} (g : M ⟶ N) :
    g ≫ extensionUnit f N=extensionUnit f M ≫ (restrictScalars f).map (extendMap f g) := by
  apply Mod_.hom_ext
  change g.hom ≫ (extensionUnit f N).hom=(extensionUnit f M).hom ≫ (extendMap f g).hom
  rw [extensionUnit_hom,extensionUnit_hom]
  dsimp only [extensionUnitHom]
  rw [Category.assoc,Category.assoc,extensionπ_map]
  rw [← whisker_exchange_assoc,← leftUnitor_inv_naturality_assoc]

def scalarUnit (f : A ⟶ B) : 𝟭 (LeftModule A) ⟶ extendScalars f ⋙ restrictScalars f where
  app := extensionUnit f
  naturality := by intro M N g; exact extensionUnit_naturality f g

theorem extensionCounit_naturality (f : A ⟶ B) {M N : LeftModule B} (g : M ⟶ N) :
    extendMap f ((restrictScalars f).map g) ≫ extensionCounit f N=extensionCounit f M ≫ g := by
  apply Mod_.hom_ext
  apply coequalizer.hom_ext
  change extensionπ f ((restrictScalars f).obj M) ≫
      ((extendMap f ((restrictScalars f).map g)).hom ≫ extensionCounitHom f N)=
    extensionπ f ((restrictScalars f).obj M) ≫ (extensionCounitHom f M ≫ g.hom)
  rw [← Category.assoc,extensionπ_map,Category.assoc,extensionπ_counit,
    ← Category.assoc,extensionπ_counit]
  exact (IsMod_Hom.smul_hom (A:=B.X) (f:=g.hom)).symm

def scalarCounit (f : A ⟶ B) : restrictScalars f ⋙ extendScalars f ⟶ 𝟭 (LeftModule B) where
  app := extensionCounit f
  naturality := by intro M N g; exact extensionCounit_naturality f g

def rightScalarMap (f : A ⟶ B) : rightRegularModule A ⟶
    MaoLuDerivedTensor.forgetLeftActionObj (scalarBimodule f) :=
  (MaoLuDerivedTensor.forgetLeftAction A A).map (scalarRegularMap f)

theorem extensionUnit_tensor_formula (f : A ⟶ B) (P : LeftModule A) :
    (extensionUnit f P).hom=(regularRelativeTensorIso P).inv ≫ relativeTensorMap (rightScalarMap f) (𝟙 P) := by
  rw [extensionUnit_hom]
  change _=((λ_ P.X).inv ≫ (η[A.X] ▷ P.X) ≫ relativeTensorπ (rightRegularModule A) P) ≫
    relativeTensorMap (rightScalarMap f) (𝟙 P)
  rw [Category.assoc,Category.assoc,relativeTensorπ_map]
  change _=(λ_ P.X).inv ≫ (η[A.X] ▷ P.X) ≫ (f.hom ⊗ₘ 𝟙 P.X) ≫ extensionπ f P
  rw [tensorHom_id,← comp_whiskerRight_assoc,IsMon_Hom.one_hom f.hom]
  rfl

theorem extensionUnit_quasiIso (f : A ⟶ B) (hf : QuasiIso f.hom) (P : LeftModule A)
    (hP : IsKProjective P) : IsQuasiIso (extensionUnit f P) := by
  letI : HasDerivedCategory.{u+1} (ModuleCat.{u} R) := HasDerivedCategory.standard _
  have ht : QuasiIso (relativeTensorMap (rightScalarMap f) (𝟙 P)) :=
    relativeTensorMap_quasiIso_of_left_flat _ _ hf (inferInstanceAs (QuasiIso (𝟙 P.X)))
      (isKProjective_isKFlat P hP) (isKProjective_isKFlat P hP)
  change QuasiIso (extensionUnit f P).hom
  rw [extensionUnit_tensor_formula]
  letI := ht
  exact DGAlgebra.quasiIso_comp _ _

theorem extendMap_quasiIso (f : A ⟶ B) (hf : QuasiIso f.hom)
    {P Q : LeftModule A} (g : P ⟶ Q) (hP : IsKProjective P) (hQ : IsKProjective Q)
    (hg : IsQuasiIso g) : IsQuasiIso (extendMap f g) := by
  haveI : QuasiIso (extensionUnit f P).hom := extensionUnit_quasiIso f hf P hP
  haveI : QuasiIso (extensionUnit f Q).hom := extensionUnit_quasiIso f hf Q hQ
  haveI : QuasiIso g.hom := hg
  haveI : QuasiIso ((extensionUnit f P).hom ≫ (extendMap f g).hom) := by
    have he := congrArg (fun t => t.hom) (extensionUnit_naturality f g)
    change g.hom ≫ (extensionUnit f Q).hom=(extensionUnit f P).hom ≫ (extendMap f g).hom at he
    rw [← he]
    exact DGAlgebra.quasiIso_comp _ _
  exact _root_.quasiIso_of_comp_left (extensionUnit f P).hom (extendMap f g).hom

end
end MaoLuScalar

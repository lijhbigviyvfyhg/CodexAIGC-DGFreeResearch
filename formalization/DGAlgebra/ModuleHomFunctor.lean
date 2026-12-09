import DGAlgebra.ModuleLinear
import DGAlgebra.LinearOpposite
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! The actual A-linear Hom complex as a base-ring linear bifunctor. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleHomPostcompCochain (M : LeftModule A) {N N' : LeftModule A}
    (f : N ⟶ N') (n : ℤ) : aLinearCochains M N n →ₗ[R] aLinearCochains M N' n where
  toFun z := moduleCochainComp z (strictMapToModuleCocycle f).val (add_zero n)
  map_add' z w := Subtype.ext (Cochain.add_comp z.val w.val _ (add_zero n))
  map_smul' r z := Subtype.ext (Cochain.smul_comp r z.val _ (add_zero n))

def moduleHomPrecompCochain {M M' : LeftModule A} (f : M' ⟶ M)
    (N : LeftModule A) (n : ℤ) : aLinearCochains M N n →ₗ[R] aLinearCochains M' N n where
  toFun z := moduleCochainComp (strictMapToModuleCocycle f).val z (zero_add n)
  map_add' z w := Subtype.ext (Cochain.comp_add _ z.val w.val (zero_add n))
  map_smul' r z := Subtype.ext (Cochain.comp_smul _ r z.val (zero_add n))

def moduleHomPostcomp (M : LeftModule A) {N N' : LeftModule A} (f : N ⟶ N') :
    moduleHomComplex M N ⟶ moduleHomComplex M N' where
  f n := ModuleCat.ofHom (moduleHomPostcompCochain M f n)
  comm' n m h := by
    change n + 1 = m at h
    subst m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change δ n (n + 1) (z.val.comp (Cochain.ofHom f.hom) (add_zero n)) =
      (δ n (n + 1) z.val).comp (Cochain.ofHom f.hom) (add_zero (n + 1))
    rw [δ_comp z.val (Cochain.ofHom f.hom) (add_zero n) (n + 1) 1 (n + 1)
      rfl rfl rfl, δ_ofHom]
    simp

def moduleHomPrecomp {M M' : LeftModule A} (f : M' ⟶ M) (N : LeftModule A) :
    moduleHomComplex M N ⟶ moduleHomComplex M' N where
  f n := ModuleCat.ofHom (moduleHomPrecompCochain f N n)
  comm' n m h := by
    change n + 1 = m at h
    subst m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change δ n (n + 1) ((Cochain.ofHom f.hom).comp z.val (zero_add n)) =
      (Cochain.ofHom f.hom).comp (δ n (n + 1) z.val) (zero_add (n + 1))
    rw [δ_comp (Cochain.ofHom f.hom) z.val (zero_add n) 1 (n + 1) (n + 1)
      rfl rfl rfl, δ_ofHom]
    simp

@[simp]
theorem moduleHomPostcomp_id (M N : LeftModule A) :
    moduleHomPostcomp M (𝟙 N) = 𝟙 (moduleHomComplex M N) := by
  ext n z
  apply Subtype.ext
  exact Cochain.comp_id _

@[simp]
theorem moduleHomPrecomp_id (M N : LeftModule A) :
    moduleHomPrecomp (𝟙 M) N = 𝟙 (moduleHomComplex M N) := by
  ext n z
  apply Subtype.ext
  exact Cochain.id_comp _

@[simp]
theorem moduleHomPostcomp_comp (M : LeftModule A) {N N' N'' : LeftModule A}
    (f : N ⟶ N') (g : N' ⟶ N'') :
    moduleHomPostcomp M (f ≫ g) = moduleHomPostcomp M f ≫ moduleHomPostcomp M g := by
  ext n z
  apply Subtype.ext
  change z.val.comp (Cochain.ofHom (f ≫ g).hom) (add_zero n) =
    (z.val.comp (Cochain.ofHom f.hom) (add_zero n)).comp (Cochain.ofHom g.hom) (add_zero n)
  rw [Mod_.comp_hom', Cochain.ofHom_comp]
  exact (Cochain.comp_assoc _ _ _ (add_zero n) rfl (by omega)).symm

@[simp]
theorem moduleHomPrecomp_comp {M M' M'' : LeftModule A} (f : M' ⟶ M)
    (g : M'' ⟶ M') (N : LeftModule A) :
    moduleHomPrecomp (g ≫ f) N = moduleHomPrecomp f N ≫ moduleHomPrecomp g N := by
  ext n z
  apply Subtype.ext
  change (Cochain.ofHom (g ≫ f).hom).comp z.val (zero_add n) =
    (Cochain.ofHom g.hom).comp ((Cochain.ofHom f.hom).comp z.val (zero_add n)) (zero_add n)
  rw [Mod_.comp_hom', Cochain.ofHom_comp]
  exact Cochain.comp_assoc _ _ _ rfl (zero_add n) (by omega)

@[reassoc]
theorem moduleHomPrecomp_postcomp {M M' N N' : LeftModule A} (f : M' ⟶ M) (g : N ⟶ N') :
    moduleHomPrecomp f N ≫ moduleHomPostcomp M' g =
      moduleHomPostcomp M g ≫ moduleHomPrecomp f N' := by
  ext n z
  apply Subtype.ext
  change ((Cochain.ofHom f.hom).comp z.val (zero_add n)).comp
    (Cochain.ofHom g.hom) (add_zero n) =
      (Cochain.ofHom f.hom).comp (z.val.comp (Cochain.ofHom g.hom) (add_zero n)) (zero_add n)
  exact Cochain.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)

def moduleHomCovariant (M : LeftModule A) : LeftModule A ⥤ Complex R where
  obj N := moduleHomComplex M N
  map f := moduleHomPostcomp M f

def moduleHomFunctor (A : Algebra R) : (LeftModule A)ᵒᵖ ⥤ LeftModule A ⥤ Complex R where
  obj M := moduleHomCovariant M.unop
  map f :=
    { app N := moduleHomPrecomp f.unop N
      naturality _ _ g := (moduleHomPrecomp_postcomp f.unop g).symm }
  map_id M := by apply NatTrans.ext; funext N; exact moduleHomPrecomp_id M.unop N
  map_comp f g := by apply NatTrans.ext; funext N; exact moduleHomPrecomp_comp f.unop g.unop N

instance moduleHomCovariant_additive (M : LeftModule A) : (moduleHomCovariant M).Additive where
  map_add := by
    intro N N' f g
    ext n z
    apply Subtype.ext
    change z.val.comp (Cochain.ofHom (f + g).hom) (add_zero n) = _
    rw [leftModule_add_hom, Cochain.ofHom_add, Cochain.comp_add]
    rfl

instance moduleHomCovariant_linear (M : LeftModule A) : (moduleHomCovariant M).Linear R where
  map_smul f r := by
    ext n z
    apply Subtype.ext
    change z.val.comp (Cochain.ofHom (r • f).hom) (add_zero n) = _
    rw [leftModule_smul_hom, cochain_ofHom_smul, Cochain.comp_smul]
    rfl

instance moduleHomFunctor_additive : (moduleHomFunctor A).Additive where
  map_add := by
    intro M M' f g
    apply NatTrans.ext
    funext N
    ext n z
    apply Subtype.ext
    change (Cochain.ofHom (f.unop + g.unop).hom).comp z.val (zero_add n) = _
    rw [leftModule_add_hom, Cochain.ofHom_add, Cochain.add_comp]
    rfl

instance moduleHomFunctor_linear : (moduleHomFunctor A).Linear R where
  map_smul f r := by
    apply NatTrans.ext
    funext N
    ext n z
    apply Subtype.ext
    change (Cochain.ofHom (r • f.unop).hom).comp z.val (zero_add n) = _
    rw [leftModule_smul_hom, cochain_ofHom_smul, Cochain.smul_comp]
    rfl

end DGAlgebra

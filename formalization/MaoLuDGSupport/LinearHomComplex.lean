import DGAlgebra.HomComplex
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! The actual base-linear internal Hom complex before any A-linearity restriction. -/

universe u
open CategoryTheory HomologicalComplex CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def linearHomComplex (K L : Complex.{u, u} R) : Complex.{u, u} R where
  X n := ModuleCat.of R (Cochain K L n)
  d n m := ModuleCat.ofHom (δ_hom R K L n m)
  shape n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact δ_shape n m h z
  d_comp_d' n m k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact δ_δ n m k z

def linearHomPostcompCochain (M : Complex.{u, u} R) {N N' : Complex.{u, u} R}
    (f : N ⟶ N') (n : ℤ) : Cochain M N n →ₗ[R] Cochain M N' n where
  toFun z := Cochain.comp z (Cochain.ofHom f) (add_zero n)
  map_add' z w := (Cochain.add_comp z w _ (add_zero n))
  map_smul' r z := (Cochain.smul_comp r z _ (add_zero n))

def linearHomPrecompCochain {M M' : Complex.{u, u} R} (f : M' ⟶ M)
    (N : Complex.{u, u} R) (n : ℤ) : Cochain M N n →ₗ[R] Cochain M' N n where
  toFun z := Cochain.comp (Cochain.ofHom f) z (zero_add n)
  map_add' z w := (Cochain.comp_add _ z w (zero_add n))
  map_smul' r z := (Cochain.comp_smul _ r z (zero_add n))

def linearHomPostcomp (M : Complex.{u, u} R) {N N' : Complex.{u, u} R} (f : N ⟶ N') :
    linearHomComplex M N ⟶ linearHomComplex M N' where
  f n := ModuleCat.ofHom (linearHomPostcompCochain M f n)
  comm' n m h := by
    change n + 1 = m at h
    subst m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change δ n (n + 1) (z.comp (Cochain.ofHom f) (add_zero n)) =
      (δ n (n + 1) z).comp (Cochain.ofHom f) (add_zero (n + 1))
    rw [δ_comp z (Cochain.ofHom f) (add_zero n) (n + 1) 1 (n + 1)
      rfl rfl rfl, δ_ofHom]
    simp

def linearHomPrecomp {M M' : Complex.{u, u} R} (f : M' ⟶ M) (N : Complex.{u, u} R) :
    linearHomComplex M N ⟶ linearHomComplex M' N where
  f n := ModuleCat.ofHom (linearHomPrecompCochain f N n)
  comm' n m h := by
    change n + 1 = m at h
    subst m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change δ n (n + 1) ((Cochain.ofHom f).comp z (zero_add n)) =
      (Cochain.ofHom f).comp (δ n (n + 1) z) (zero_add (n + 1))
    rw [δ_comp (Cochain.ofHom f) z (zero_add n) 1 (n + 1) (n + 1)
      rfl rfl rfl, δ_ofHom]
    simp

@[simp]
theorem linearHomPostcomp_id (M N : Complex.{u, u} R) :
    linearHomPostcomp M (𝟙 N) = 𝟙 (linearHomComplex M N) := by
  ext n z
  change z.comp (Cochain.ofHom (𝟙 N)) (add_zero n) = z
  exact Cochain.comp_id z

@[simp]
theorem linearHomPrecomp_id (M N : Complex.{u, u} R) :
    linearHomPrecomp (𝟙 M) N = 𝟙 (linearHomComplex M N) := by
  ext n z
  change (Cochain.ofHom (𝟙 M)).comp z (zero_add n) = z
  exact Cochain.id_comp z

@[simp]
theorem linearHomPostcomp_comp (M : Complex.{u, u} R) {N N' N'' : Complex.{u, u} R}
    (f : N ⟶ N') (g : N' ⟶ N'') :
    linearHomPostcomp M (f ≫ g) = linearHomPostcomp M f ≫ linearHomPostcomp M g := by
  ext n z
  change z.comp (Cochain.ofHom (f ≫ g)) (add_zero n) =
    (z.comp (Cochain.ofHom f) (add_zero n)).comp (Cochain.ofHom g) (add_zero n)
  rw [Cochain.ofHom_comp]
  exact (Cochain.comp_assoc _ _ _ (add_zero n) rfl (by omega)).symm

@[simp]
theorem linearHomPrecomp_comp {M M' M'' : Complex.{u, u} R} (f : M' ⟶ M)
    (g : M'' ⟶ M') (N : Complex.{u, u} R) :
    linearHomPrecomp (g ≫ f) N = linearHomPrecomp f N ≫ linearHomPrecomp g N := by
  ext n z
  change (Cochain.ofHom (g ≫ f)).comp z (zero_add n) =
    (Cochain.ofHom g).comp ((Cochain.ofHom f).comp z (zero_add n)) (zero_add n)
  rw [Cochain.ofHom_comp]
  exact Cochain.comp_assoc _ _ _ rfl (zero_add n) (by omega)

@[reassoc]
theorem linearHomPrecomp_postcomp {M M' N N' : Complex.{u, u} R} (f : M' ⟶ M) (g : N ⟶ N') :
    linearHomPrecomp f N ≫ linearHomPostcomp M' g =
      linearHomPostcomp M g ≫ linearHomPrecomp f N' := by
  ext n z
  change ((Cochain.ofHom f).comp z (zero_add n)).comp
    (Cochain.ofHom g) (add_zero n) =
      (Cochain.ofHom f).comp (z.comp (Cochain.ofHom g) (add_zero n)) (zero_add n)
  exact Cochain.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)

def linearHomCovariant (M : Complex.{u, u} R) : Complex.{u, u} R ⥤ Complex R where
  obj N := linearHomComplex M N
  map f := linearHomPostcomp M f

def linearHomFunctor : (Complex.{u, u} R)ᵒᵖ ⥤ Complex.{u, u} R ⥤ Complex R where
  obj M := linearHomCovariant M.unop
  map f :=
    { app N := linearHomPrecomp f.unop N
      naturality _ _ g := (linearHomPrecomp_postcomp f.unop g).symm }
  map_id M := by apply NatTrans.ext; funext N; exact linearHomPrecomp_id M.unop N
  map_comp f g := by apply NatTrans.ext; funext N; exact linearHomPrecomp_comp f.unop g.unop N


end DGAlgebra

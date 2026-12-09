import MaoLuFiniteCohomology.Support.InternalModuleMonoLift
import MaoLuFiniteCohomology.Support.ComplexMonicFactorization
import DGAlgebra.ModuleCochainComponents
import DGAlgebra.GradedAction

universe u
open CategoryTheory HomologicalComplex MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

structure DGSubmodule (P : LeftModule A) where
  component : ∀ p : ℤ, Submodule R (P.X.X p)
  differential_mem : ∀ i j : ℤ, ∀ x : P.X.X i, x ∈ component i → P.X.d i j x ∈ component j
  action_mem : ∀ i p q : ℤ, ∀ h : i + p = q, ∀ a : A.X.X i, ∀ x : P.X.X p,
    x ∈ component p → homogeneousAction P i p q h a x ∈ component q

namespace DGSubmodule
variable {P : LeftModule A} (S : DGSubmodule P)

def complex : Complex.{u,u} R where
  X p := ModuleCat.of R (S.component p)
  d i j := ModuleCat.ofHom (((P.X.d i j).hom.comp (S.component i).subtype).codRestrict
    (S.component j) (fun x => S.differential_mem i j x.val x.property))
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : P.X.X i ⟶ P.X.X j => f x.val) (P.X.shape i j h)
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : P.X.X i ⟶ P.X.X k => f x.val) (P.X.d_comp_d i j k)

def inclusionComplex : S.complex ⟶ P.X where
  f p := ModuleCat.ofHom (S.component p).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

instance inclusionComplex_component_mono (p : ℤ) : Mono (S.inclusionComplex.f p) :=
  (ModuleCat.mono_iff_injective _).2 Subtype.coe_injective

instance inclusionComplex_mono : Mono S.inclusionComplex :=
  mono_of_mono_f _ (fun _ => inferInstance)

def actionLinear (i p q : ℤ) (h : i + p = q) :
    A.X.X i →ₗ[R] (S.component p) →ₗ[R] (S.component q) where
  toFun a := ((homogeneousAction P i p q h a).comp (S.component p).subtype).codRestrict
    (S.component q) (fun x => S.action_mem i p q h a x.val x.property)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : P.X.X p →ₗ[R] P.X.X q => f x.val)
      ((homogeneousAction P i p q h).map_add a b)
  map_smul' r a := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : P.X.X p →ₗ[R] P.X.X q => f x.val)
      ((homogeneousAction P i p q h).map_smul r a)

def actionComponent (i p q : ℤ) (h : i + p = q) : A.X.X i ⊗ S.complex.X p ⟶ S.complex.X q :=
  ModuleCat.ofHom (TensorProduct.lift (S.actionLinear i p q h))

theorem actionComponent_inclusion (i p q : ℤ) (h : i + p = q) :
    S.actionComponent i p q h ≫ S.inclusionComplex.f q =
      (A.X.X i ◁ S.inclusionComplex.f p) ≫ DGAlgebra.actionComponent P i p q h := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a x
  rfl

def actionComponentFactor (q : ℤ) : (A.X ⊗ S.complex).X q ⟶ S.complex.X q :=
  mapBifunctorDesc (K₁ := A.X) (K₂ := S.complex) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ) (fun i p h => S.actionComponent i p q h)

theorem actionComponentFactor_inclusion (q : ℤ) :
    S.actionComponentFactor q ≫ S.inclusionComplex.f q =
      ((A.X ◁ S.inclusionComplex) ≫ actionMap P).f q := by
  apply mapBifunctor.hom_ext (K₁ := A.X) (K₂ := S.complex) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i p h
  change ιTensorObj A.X S.complex i p q h ≫ (S.actionComponentFactor q ≫ S.inclusionComplex.f q) =
    ιTensorObj A.X S.complex i p q h ≫ ((A.X ◁ S.inclusionComplex).f q ≫ (actionMap P).f q)
  rw [← Category.assoc]
  change (ιTensorObj A.X S.complex i p q h ≫ mapBifunctorDesc
    (fun i p h => S.actionComponent i p q h)) ≫ S.inclusionComplex.f q = _
  rw [ι_mapBifunctorDesc, S.actionComponent_inclusion, ← Category.assoc,
    tensorLeft_component_map A.X S.inclusionComplex i p q h]
  exact (Category.assoc _ _ _).symm

def action : A.X ⊗ S.complex ⟶ S.complex :=
  complexHomOfMonicFactorization S.inclusionComplex ((A.X ◁ S.inclusionComplex) ≫ actionMap P)
    S.actionComponentFactor S.actionComponentFactor_inclusion

theorem action_inclusion : S.action ≫ S.inclusionComplex = (A.X ◁ S.inclusionComplex) ≫ actionMap P :=
  complexHomOfMonicFactorization_comp _ _ _ _

def toModule : LeftModule A :=
  InternalModule.moduleOfMono P S.inclusionComplex S.action S.action_inclusion

def inclusion : S.toModule ⟶ P :=
  InternalModule.moduleOfMonoInclusion P S.inclusionComplex S.action S.action_inclusion

theorem inclusion_hom : S.inclusion.hom = S.inclusionComplex := rfl

instance inclusion_mono : Mono S.inclusion :=
  (forgetModule A).mono_of_mono_map (by change Mono S.inclusionComplex; infer_instance)

end DGSubmodule
end DGAlgebra

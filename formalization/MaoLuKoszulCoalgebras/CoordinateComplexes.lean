import MaoLuKoszulCoalgebras.TensorCoordinates
import DGAlgebra.ModuleTransport

namespace MaoLuKoszulCoalgebras
open CategoryTheory HomologicalComplex DGAlgebra
open scoped TensorProduct
noncomputable section
variable {k : Type} [Field k]

/-- Conjugate every actual differential by specified isomorphisms of components. -/
def coordinateComplex (K : Complex k) (V : ℤ→ModuleCat.{0} k)
    (e : ∀ q, V q≅K.X q) : Complex k where
  X := V
  d p q := (e p).hom ≫ K.d p q ≫ (e q).inv
  shape p q h := by rw [K.shape p q h]; simp
  d_comp_d' p q r _ _ := by
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    simp [← Category.assoc,K.d_comp_d]

def coordinateComplexIso (K : Complex k) (V : ℤ→ModuleCat.{0} k)
    (e : ∀ q, V q≅K.X q) : coordinateComplex K V e≅K :=
  HomologicalComplex.Hom.isoOfComponents e (by
    intro p q _
    change (e p).hom ≫ K.d p q=(e p).hom ≫ K.d p q ≫ (e q).inv ≫ (e q).hom
    simp)

def tensorCoordinateComplex {A : DGAlgebra.Algebra k} (n : ℕ) (M : LeftModule A)
    (hX : ∀ q, ModuleCat.of k (Fin n→A.X.X q)≅M.X.X q) : Complex k :=
  coordinateComplex M.X (fun q => ModuleCat.of k (A.X.X q⊗[k]DualTruncated k n))
    (fun q => (tensorBasisCoefficients k n (A.X.X q)).toModuleIso ≪≫ hX q)

def tensorCoordinateIso {A : DGAlgebra.Algebra k} (n : ℕ) (M : LeftModule A)
    (hX : ∀ q, ModuleCat.of k (Fin n→A.X.X q)≅M.X.X q) :
    tensorCoordinateComplex n M hX≅M.X :=
  coordinateComplexIso M.X _ _

/-- The actual DG action is transported along an actual chain isomorphism. -/
def tensorCoordinateModule {A : DGAlgebra.Algebra k} (n : ℕ) (M : LeftModule A)
    (hX : ∀ q, ModuleCat.of k (Fin n→A.X.X q)≅M.X.X q) : LeftModule A :=
  InternalModule.transport M (tensorCoordinateIso n M hX).symm

def tensorCoordinateModuleIso {A : DGAlgebra.Algebra k} (n : ℕ) (M : LeftModule A)
    (hX : ∀ q, ModuleCat.of k (Fin n→A.X.X q)≅M.X.X q) :
    tensorCoordinateModule n M hX≅M :=
  (InternalModule.transportIso M (tensorCoordinateIso n M hX).symm).symm

end
end MaoLuKoszulCoalgebras

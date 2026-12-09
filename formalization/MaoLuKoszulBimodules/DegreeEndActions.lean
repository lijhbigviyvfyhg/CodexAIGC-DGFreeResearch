import MaoLuKoszulCoalgebras

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex MaoLuDG MaoLuResolution MaoLuExt DGAlgebra
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

/-- Restrict the actual closed, degree-preserving A-linear endomorphisms to one degree. -/
def zeroEndDegree (S : FiniteSemiFree D n) (q : ℤ) :
    zeroEnd S→ₐ[k]Module.End k (zVectorPiece k n q) where
  toFun f := {
    toFun v := ⟨f.val v.val,f.property.1 q v.val v.property⟩
    map_add' v w := Subtype.ext (f.val.map_add v.val w.val)
    map_smul' r v := Subtype.ext ((f.val.restrictScalars k).map_smul r v.val) }
  map_one' := by apply LinearMap.ext; intro v; apply Subtype.ext; rfl
  map_mul' f g := by apply LinearMap.ext; intro v; apply Subtype.ext; rfl
  map_zero' := by apply LinearMap.ext; intro v; apply Subtype.ext; rfl
  map_add' f g := by apply LinearMap.ext; intro v; apply Subtype.ext; rfl
  commutes' r := by apply LinearMap.ext; intro v; apply Subtype.ext; rfl

theorem zeroEndDegree_val (S : FiniteSemiFree D n) (q : ℤ)
    (f : zeroEnd S) (v : zVectorPiece k n q) :
    (zeroEndDegree S q f v).val=f.val v.val := rfl

def resolutionScalar (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (q : ℤ) (s : E) : zVectorPiece k n q→ₗ[k]zVectorPiece k n q :=
  zeroEndDegree S q (φ s)

def resolutionComponentModule (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (q : ℤ) : Module E (zVectorPiece k n q) :=
  Module.compHom (zVectorPiece k n q) ((zeroEndDegree S q).comp φ).toRingHom

theorem resolutionComponent_smul (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (q : ℤ) (s : E) (v : zVectorPiece k n q) :
    letI := resolutionComponentModule S φ q
    s • v=resolutionScalar S φ q s v := rfl

theorem resolutionScalar_chain (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (p q : ℤ) (s : E) (v : zVectorPiece k n p) :
    (vectorComplex S).d p q (resolutionScalar S φ p s v)=
      resolutionScalar S φ q s ((vectorComplex S).d p q v) := by
  have he := (zeroEndChain S (φ s)).comm p q
  exact congrArg (fun f : (vectorComplex S).X p⟶(vectorComplex S).X q => f v) he

end
end MaoLuKoszulBimodules

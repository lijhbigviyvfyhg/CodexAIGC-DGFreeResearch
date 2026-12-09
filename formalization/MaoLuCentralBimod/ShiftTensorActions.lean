import MaoLuCentralBimod.RegularScalar
import MaoLuCentralBimod.ShiftFlat

namespace MaoLuCentralBimod
open CategoryTheory MonoidalCategory HomologicalComplex Limits DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuDerivedTensor MaoLuTwistFaithful MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem scalarEnd_naturality {M N : LeftModule (constantAlgebra (R := R) S)} (f : M ⟶ N) (s : S) :
    scalarEnd M s ≫ f = f ≫ scalarEnd N s := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact morphism_smul f q s m

theorem centralTensorScalar_leftIso (M N : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    centralTensorScalar M N s ≫ (centralLeftTensorIso M N).hom =
      (centralLeftTensorIso M N).hom ≫ (centralTensorFunctor M).map (scalarEnd N s) := by
  let F := centralTensorFunctor M
  let g := (forgetRightAction _ _).map (centralScalarEnd N s)
  let c := (centralLeftIso N).hom
  exact (congrArg (fun t => t ≫ F.map c) (centralTensorScalar_covariant M N s)).trans
    ((F.map_comp g c).symm.trans
      ((congrArg F.map ((centralLeftNatIso (R := R) (S := S)).hom.naturality (scalarEnd N s))).trans
        (F.map_comp c (scalarEnd N s))))

theorem shiftTensorUnderlyingIso_scalar (n m : ℤ) (s : S) :
    centralTensorScalar (shiftedRegular (R := R) (S := S) n) (shiftedRegular (R := R) (S := S) m) s ≫
        (shiftTensorUnderlyingIso (R := R) (S := S) n m).hom =
      (shiftTensorUnderlyingIso (R := R) (S := S) n m).hom ≫
        (scalarEnd (shiftedRegular (R := R) (S := S) (n+m)) s).hom := by
  let A := constantAlgebra (R := R) S
  let M := shiftedRegular (R := R) (S := S) n
  let P := forgetLeftActionObj (centralBimodule M)
  let N := regularModule A
  let F := relativeTensorDGFunctor P
  let G := shiftFunctor (Complex R) m
  let c := (centralLeftTensorIso M (shiftModule N m)).hom
  let u := (F.shiftIso N m).hom
  let v := G.map (relativeTensorRegularIso P).hom
  let w := (moduleShiftAddIso N n m).inv.hom
  have h1 := centralTensorScalar_leftIso M (shiftModule N m) s
  have h2 : F.toFunctor.map (scalarEnd (shiftModule N m) s) ≫ u =
      u ≫ G.map (F.toFunctor.map (scalarEnd N s)) := by
    rw [scalarEnd_shift]
    exact F.shiftHom_naturality (scalarEnd N s) m
  have h3 : G.map (F.toFunctor.map (scalarEnd N s)) ≫ v = v ≫ G.map (scalarEnd M s).hom := by
    exact (G.map_comp _ _).symm.trans
      ((congrArg G.map (relativeTensorScalar_regular M s)).trans (G.map_comp _ _))
  have h4 : G.map (scalarEnd M s).hom ≫ w = w ≫ (scalarEnd (shiftedRegular (R := R) (S := S) (n+m)) s).hom := by
    have h := congrArg (fun f => f.hom) (scalarEnd_naturality (moduleShiftAddIso N n m).inv s)
    have hs : (scalarEnd (shiftModule M m) s).hom = G.map (scalarEnd M s).hom :=
      (congrArg (fun f => f.hom) (scalarEnd_shift M s m)).trans (moduleShiftFunctor_map_hom _ m)
    exact (congrArg (fun t => t ≫ w) hs.symm).trans h
  change centralTensorScalar M (shiftModule N m) s ≫ (c ≫ u ≫ v ≫ w) =
    (c ≫ u ≫ v ≫ w) ≫ (scalarEnd (shiftedRegular (R := R) (S := S) (n+m)) s).hom
  calc
    _ = (centralTensorScalar M (shiftModule N m) s ≫ c) ≫ u ≫ v ≫ w := by simp only [Category.assoc]
    _ = (c ≫ F.toFunctor.map (scalarEnd (shiftModule N m) s)) ≫ u ≫ v ≫ w :=
      congrArg (fun t => t ≫ u ≫ v ≫ w) h1
    _ = c ≫ (F.toFunctor.map (scalarEnd (shiftModule N m) s) ≫ u) ≫ v ≫ w := by simp only [Category.assoc]
    _ = c ≫ (u ≫ G.map (F.toFunctor.map (scalarEnd N s))) ≫ v ≫ w :=
      congrArg (fun t => c ≫ t ≫ v ≫ w) h2
    _ = c ≫ u ≫ (G.map (F.toFunctor.map (scalarEnd N s)) ≫ v) ≫ w := by simp only [Category.assoc]
    _ = c ≫ u ≫ (v ≫ G.map (scalarEnd M s).hom) ≫ w :=
      congrArg (fun t => c ≫ u ≫ t ≫ w) h3
    _ = c ≫ u ≫ v ≫ (G.map (scalarEnd M s).hom ≫ w) := by simp only [Category.assoc]
    _ = c ≫ u ≫ v ≫ (w ≫ (scalarEnd (shiftedRegular (R := R) (S := S) (n+m)) s).hom) :=
      congrArg (fun t => c ≫ u ≫ v ≫ t) h4
    _ = _ := by simp only [Category.assoc]

def shiftTensorIso (n m : ℤ) :
    centralTensor (centralShift (R := R) (S := S) n) (centralShift (R := R) (S := S) m) ≅
      centralShift (R := R) (S := S) (n+m) :=
  bimoduleIsoOfScalar (shiftTensorUnderlyingIso n m) (fun s =>
    (congrArg (fun t => t ≫ (shiftTensorUnderlyingIso (R := R) (S := S) n m).hom)
      (centralTensorScalar_left (shiftedRegular n) (shiftedRegular m) s)).trans
        ((shiftTensorUnderlyingIso_scalar n m s).trans
          (congrArg (fun t => (shiftTensorUnderlyingIso (R := R) (S := S) n m).hom ≫ t)
            (centralScalarEnd_leftElement (shiftedRegular (n+m)) s)))) (fun s =>
    (congrArg (fun t => t ≫ (shiftTensorUnderlyingIso (R := R) (S := S) n m).hom)
      (centralTensorScalar_right (shiftedRegular n) (shiftedRegular m) s)).trans
        ((shiftTensorUnderlyingIso_scalar n m s).trans
          (congrArg (fun t => (shiftTensorUnderlyingIso (R := R) (S := S) n m).hom ≫ t)
            (centralScalarEnd_rightElement (shiftedRegular (n+m)) s))))

end
end MaoLuCentralBimod

import MaoLuDG.PolynomialPresentation
import MaoLuDG.CohomologyDegree

namespace MaoLuDG
noncomputable section
variable {R : Type} [CommRing R]

/-- The weight-(1,2) monomial left after imposing z²=0. -/
def presentationBasis (R : Type) [CommRing R] (n : ℕ) : PaperCohomologyPresentation R :=
  if n%2=0 then presentationC R^(n/2) else presentationZ R*presentationC R^(n/2)

def presentationDegree (R : Type) [CommRing R] (n : ℕ) : Submodule R (PaperCohomologyPresentation R) :=
  Submodule.span R {presentationBasis R n}

def cohomologyBasis {D : DGData R} (G : CycleGenerators D) (n : ℕ) : CohomologyRing D :=
  if n%2=0 then cClass G^(n/2) else zClass G*cClass G^(n/2)

theorem cohomologyBasis_degree {D : DGData R} (G : CycleGenerators D) (hc : InDegree 2 G.c) (n : ℕ) :
    cohomologyBasis G n ∈ cohomologyDegree D n := by
  unfold cohomologyBasis
  split_ifs with hp
  · rw [cClass_pow]
    apply closedClass_mem_degree
    have h:=inDegree_pow hc (n/2)
    convert h using 1 <;> omega
  · rw [zClass_mul_cClass_pow]
    apply closedClass_mem_degree
    have h:=inDegree_mul (inDegree_gen (R:=R) 2) (inDegree_pow hc (n/2))
    convert h using 1 <;> omega

theorem presentationBasis_map {D : DGData R} (G : CycleGenerators D)
    (e : PaperCohomologyPresentation R ≃ₐ[R] CohomologyRing D)
    (hz : e (presentationZ R)=zClass G) (hc : e (presentationC R)=cClass G) (n : ℕ) :
    e (presentationBasis R n)=cohomologyBasis G n := by
  unfold presentationBasis cohomologyBasis
  split_ifs <;> simp only [map_mul,map_pow,hz,hc]

theorem presentation_graded {D : DGData R} (G : CycleGenerators D) (hdeg : InDegree 2 G.c)
    (heven : ∀ m, NormalizeEven D.d G.c m) (hodd : ∀ m, NormalizeOdd D.d G.c m)
    (e : PaperCohomologyPresentation R ≃ₐ[R] CohomologyRing D)
    (hz : e (presentationZ R)=zClass G) (hc : e (presentationC R)=cClass G)
    (n : ℕ) (x : PaperCohomologyPresentation R) :
    x ∈ presentationDegree R n ↔ e x ∈ cohomologyDegree D n := by
  constructor
  · intro hx
    obtain ⟨r,rfl⟩:=Submodule.mem_span_singleton.mp hx
    rw [map_smul,presentationBasis_map G e hz hc]
    exact (cohomologyDegree D n).smul_mem r (cohomologyBasis_degree G hdeg n)
  · intro hx
    obtain ⟨u,hu,hux⟩:=hx
    change InDegree n u.val at hu
    change closedClass D u.val u.property=e x at hux
    have hs : ∃ r : R, e x=r • cohomologyBasis G n := by
      by_cases hp : n%2=0
      · have hn : n=2*(n/2) := by omega
        obtain ⟨r,v,_,hform⟩:=heven (n/2) u.val (hn ▸ hu) u.property
        refine ⟨r,?_⟩
        rw [cohomologyBasis,if_pos hp,cClass_pow,← hux]
        exact closedClass_normal D _ _ _ _ r v hform
      · have hn : n=2*(n/2)+1 := by omega
        obtain ⟨r,v,_,hform⟩:=hodd (n/2) u.val (hn ▸ hu) u.property
        refine ⟨r,?_⟩
        rw [cohomologyBasis,if_neg hp,zClass_mul_cClass_pow,← hux]
        exact closedClass_normal D _ _ _ _ r v hform
    obtain ⟨r,hr⟩:=hs
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r,?_⟩
    apply e.injective
    rw [map_smul,presentationBasis_map G e hz hc]
    exact hr.symm

theorem proposition2_1_graded (R : Type) [CommRing R] (n : ℕ) (x : PaperCohomologyPresentation R) :
    x ∈ presentationDegree R n ↔ proposition2_1 R x ∈ cohomologyDegree (data1 R) n :=
  presentation_graded (generators1 R) cycle1_degree
    (fun m => (normalize1_even_odd m).1) (fun m => (normalize1_even_odd m).2)
    (proposition2_1 R) (proposition2_1_z R) (proposition2_1_c R) n x

theorem proposition3_1_graded (R : Type) [CommRing R] (n : ℕ) (x : PaperCohomologyPresentation R) :
    x ∈ presentationDegree R n ↔ proposition3_1 R x ∈ cohomologyDegree (data2 R) n :=
  presentation_graded (generators2 R) cycle2_degree
    (fun m => (normalize2_even_odd m).1) (fun m => (normalize2_even_odd m).2)
    (proposition3_1 R) (proposition3_1_z R) (proposition3_1_c R) n x

theorem presentationDegree_comap (R : Type) [CommRing R] :
    presentationDegree R=fun n => (cohomologyDegree (data1 R) n).comap (proposition2_1 R).toLinearMap := by
  funext n
  apply Submodule.ext
  intro x
  exact proposition2_1_graded R n x

theorem presentationDegree_isInternal (R : Type) [CommRing R] : DirectSum.IsInternal (presentationDegree R) := by
  let e:=Submodule.orderIsoMapComap (proposition2_1 R).toLinearEquiv
  have hi : iSupIndep (presentationDegree R) := by
    rw [presentationDegree_comap]
    exact (iSupIndep_map_orderIso_iff e.symm).mpr (cohomologyDegree_independent (data1 R))
  have ht : (⨆ n, presentationDegree R n)=⊤ := by
    rw [presentationDegree_comap]
    change (⨆ n, e.symm (cohomologyDegree (data1 R) n))=⊤
    rw [← e.symm.map_iSup,cohomologyDegree_iSup]
    exact e.symm.map_top
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht

instance presentationDegree_gradedMonoid (R : Type) [CommRing R] : SetLike.GradedMonoid (presentationDegree R) where
  one_mem := (proposition2_1_graded R 0 1).mpr (by
    simpa only [map_one] using (SetLike.one_mem_graded (cohomologyDegree (data1 R))))
  mul_mem n m x y hx hy := by
    apply (proposition2_1_graded R (n+m) (x*y)).mpr
    rw [map_mul]
    exact SetLike.mul_mem_graded ((proposition2_1_graded R n x).mp hx) ((proposition2_1_graded R m y).mp hy)

instance presentationDegree_gradedAlgebra (R : Type) [CommRing R] : GradedAlgebra (presentationDegree R) :=
  (presentationDegree_isInternal R).gradedAlgebra

def cohomologyRingsEquiv (R : Type) [CommRing R] :
    CohomologyRing (data1 R) ≃ₐ[R] CohomologyRing (data2 R) :=
  (proposition2_1 R).symm.trans (proposition3_1 R)

theorem cohomologyRingsEquiv_graded (R : Type) [CommRing R] (n : ℕ) (x : CohomologyRing (data1 R)) :
    x ∈ cohomologyDegree (data1 R) n ↔ cohomologyRingsEquiv R x ∈ cohomologyDegree (data2 R) n := by
  have h1:=proposition2_1_graded R n ((proposition2_1 R).symm x)
  have h2:=proposition3_1_graded R n ((proposition2_1 R).symm x)
  simpa [cohomologyRingsEquiv] using h1.symm.trans h2

theorem cohomologyRings_equiv (R : Type) [CommRing R] :
    Nonempty (CohomologyRing (data1 R) ≃ₐ[R] CohomologyRing (data2 R)) :=
  ⟨cohomologyRingsEquiv R⟩

theorem cohomology1_mul_comm (x y : CohomologyRing (data1 R)) : x*y=y*x := by
  obtain ⟨a,rfl⟩:=(proposition2_1 R).surjective x
  obtain ⟨b,rfl⟩:=(proposition2_1 R).surjective y
  rw [← map_mul,← map_mul,mul_comm]

theorem cohomology2_mul_comm (x y : CohomologyRing (data2 R)) : x*y=y*x := by
  obtain ⟨a,rfl⟩:=(proposition3_1 R).surjective x
  obtain ⟨b,rfl⟩:=(proposition3_1 R).surjective y
  rw [← map_mul,← map_mul,mul_comm]

end
end MaoLuDG

import MaoLuLocalTilting.MinimalSocle
import MaoLuLocalTilting.StalkSupport

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
variable {S : Type} [CommRing S]

def HasCommutativeHomotopyEnd (K : CochainComplex (ModuleCat.{0} S) ℤ) : Prop :=
  ∀ f g : (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj K, f ≫ g = g ≫ f

variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ → ℕ)
  (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
include b

theorem stalk_rank_le_one [Nontrivial S] (p : ℤ) (hs : SupportedAt K p)
    (hcomm : HasCommutativeHomotopyEnd K) : rank p ≤ 1 := by
  by_contra hle
  have hr : 1 < rank p := by omega
  let i : Fin (rank p) := ⟨0,by omega⟩
  let j : Fin (rank p) := ⟨1,hr⟩
  have hij : i≠j := by intro h; have he := congrArg Fin.val h; change 0=1 at he; omega
  have hji : j≠i := Ne.symm hij
  let F : K⟶K := stalkEnd K p hs (socleComponentMap K rank b p p i j (1:S))
  let G : K⟶K := stalkEnd K p hs (socleComponentMap K rank b p p j i (1:S))
  let Q := HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)
  have he : F ≫ G = G ≫ F := supportedAt_quotient_map_injective K p hs (by
    simpa only [Functor.map_comp] using hcomm (Q.map F) (Q.map G))
  have hv := congrArg (fun f : K⟶K => basisCoordinate (b p) i (f.f p (b p i))) he
  have hz : (0:S)=1 := by
    simpa [F,G,HomologicalComplex.comp_f,ModuleCat.comp_apply,hij,hji] using hv
  exact zero_ne_one hz

theorem stalk_rank_one [Nontrivial S] (p : ℤ) (hs : SupportedAt K p)
    (ip : Fin (rank p)) (hcomm : HasCommutativeHomotopyEnd K) : rank p=1 := by
  have hle := stalk_rank_le_one K rank b p hs hcomm
  have hpos := ip.isLt
  omega

def rankOneComponentIso (p : ℤ) (hr : rank p=1) : K.X p ≅ ModuleCat.of S S :=
  (LinearEquiv.toModuleIso ((b p).reindex (finCongr hr)).equivFun) ≪≫
    (LinearEquiv.toModuleIso (LinearEquiv.piUnique S (fun _ : Fin 1 => S)))

def stalkRankOneIso [Nontrivial S] (p : ℤ) (hs : SupportedAt K p)
    (ip : Fin (rank p)) (hcomm : HasCommutativeHomotopyEnd K) :
    K ≅ (single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S) :=
  supportedAtSingleIso K p hs ≪≫
    (single (ModuleCat S) (ComplexShape.up ℤ) p).mapIso
      (rankOneComponentIso K rank b p (stalk_rank_one K rank b p hs ip hcomm))

end
end MaoLuLocalTilting

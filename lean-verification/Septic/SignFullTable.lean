import Septic.SignCurveRanks
import Septic.AlignedSigns
import Septic.BranchFiber

/-! Записка 48, §8. Три точные строки с полиномами на одних корнях.
Действие на метках, расширение и поле констант общие для всех строк. -/
namespace Septic.SignFraction
open Polynomial MulAction

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra k M]
    [Algebra E M] [IsScalarTower k E M] [IsGalois E M]
    {π : A7 ≃* (M ≃ₐ[E] M)} {x : Label → M}

def Witness (k : Type) [Field k] [Algebra k M] (π : A7 ≃* (M ≃ₐ[E] M))
    (x : Label → M) (a b c : ℕ) :=
  ∃ (P : E[X]) (v : Label → M), 0 < P.natDegree ∧ P.natDegree < 7 ∧
    (∀ i, aeval (x i) P = v i ^ 2) ∧ PermutesSeven π v ∧
    HighSquare k v ∧ RankCounts k v a b c

theorem witness (hx : PermutesSeven π x) (hi : Function.Injective x)
    (ht : Algebra.trdeg k M = 3) {r : Cardinal} {a b c : ℕ}
    (h : Rows k π r)
    (test : ∀ v : Label → M, Aligned k v → HighSquare k v →
      crossRank k v = r → RankCounts k v a b c) :
    Witness k π x a b c := by
  obtain ⟨v,hv,hj,hz,hin,hr,hd⟩ := h
  have ha : Aligned k v := fun g => ⟨(π g).restrictScalars k,fun i => (hv g i).symm⟩
  have hs : HighSquare k v :=
    ⟨ht,orbit_nonzero (k := E) (fun g => ⟨π g,hv g⟩) hj,hin,hd⟩
  obtain ⟨g,hg⟩ := moveLabel 0 1
  obtain ⟨P,hp,h7,he⟩ := polynomial_of_stabilizer π hx hi 0 (z := v 0 ^ 2)
    (fun σ hσ => (hz σ 0).trans (congrArg (fun i => v i ^ 2) (mem_stabilizer_iff.mp hσ)))
    ⟨g,fun h => (by decide : (1 : Label) ≠ 0)
      (hg.symm.trans (hin ((hz g 0).symm.trans h)))⟩
  refine ⟨P,v,hp,h7,?_,hv,hs,test v ha hs hr⟩
  intro i
  obtain ⟨σ,hσ⟩ := moveLabel 0 i
  rw [← hσ,← hx,aeval_algHom_apply,he]
  exact hz σ 0

theorem table [CharZero M] (hx : PermutesSeven π x) (hi : Function.Injective x)
    (ht : Algebra.trdeg k M = 3)
    (hr : Rows k π 1 ∧ Rows k π 2 ∧ Rows k π 3) :
    Witness k π x 0 0 64 ∧ Witness k π x 0 1 63 ∧ Witness k π x 1 7 56 := by
  refine ⟨witness hx hi ht hr.2.2 ?_,witness hx hi ht hr.2.1 ?_,witness hx hi ht hr.1 ?_⟩
  · intro v ha h h3
    apply h.row_one
    intro S hs
    rcases Finset.eq_empty_or_nonempty S with rfl|hp
    · rwa [switch_empty]
    · exact ha.other h (by rw [h3];norm_num) hs hp
  · intro v ha h h2
    exact h.row_two h2 (fun _ => ha.other h (by rw [h2];norm_num))
  · intro v ha h h1
    exact h.row_three (ha.squareMotion.axes.no_short h.dimension) h1

end Septic.SignFraction

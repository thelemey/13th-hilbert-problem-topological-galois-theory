import Septic.QuarticMotionProjectionTest
import Septic.QuarticMotionBlockOperators

/-! Записка 62. §§6,8. Доминантность обеих проекций для каждого разбиения на четыре блока. -/
namespace Septic.QuarticMotion
open Equiv Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y : Label → M} {i j : Label}
variable {k : Type} [Field k] [Algebra k M]

open Motions
variable [CharZero M]

theorem lemma_five (hg : Realizes k y) (hy : Function.Injective y)
    (ht : 2 ≤ affRank k y 0 1) (hc : (univ.image q).card = 4) :
    Big k (outerPart q y) ∧ Big k (innerPart q y) := by
  obtain ⟨i,j,hij,he⟩ := some_collision hc
  have hh : y 1 ≠ y 0 := hy.ne (by decide)
  have hr : finrank M (LinearMap.range (innerPart q)) = 3 := by
    rw [inner_range,inner_dimension hc]
  exact ⟨projection_test hh hg ht (outer_one q) (outer_rank hc) (outer_deriv q)
    (outer_action q) hij (outer_swap he),
    projection_test hh hg ht (inner_one q) hr (inner_deriv q)
    (inner_action q) hij (inner_swap he)⟩

theorem lemma_five_ratios (hg : Realizes k y) (hy : Function.Injective y)
    (ht : 2 ≤ affRank k y 0 1) (hc : (univ.image q).card = 4) :
    ∃ i j l, outerPart q y i ≠ 0 ∧ AlgebraicIndependent k
      ![outerPart q y j / outerPart q y i,outerPart q y l / outerPart q y i] :=
  (lemma_five hg hy ht hc).1.independent

end Septic.QuarticMotion

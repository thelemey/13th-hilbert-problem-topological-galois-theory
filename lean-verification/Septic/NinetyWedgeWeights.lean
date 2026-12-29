import Septic.NinetyCompound
import Septic.NinetySpectralData

/-! Записка 52. Веса внешней степени как суммы по тройкам различных осей. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical
variable {k : Type} [Field k]

def sumThree (j : Label → ℕ) (T : LabelSet 3) : ℕ := ∑ i ∈ T.val, j i

theorem sumThree_eq (j : Label → ℕ) (T : LabelSet 3) :
    sumThree j T = ∑ i, j (triLabels T i) := by
  have he : T.val = univ.map (triLabels T) := by
    ext i
    change i ∈ (T.val : Set Label) ↔ _
    rw [← triLabels_range]
    simp [Set.mem_range]
  rw [sumThree,he,sum_map]

theorem SpectrumAt.wedge {A : Matrix Label Label k} {t : k} {j : Label → ℕ}
    (h : SpectrumAt A t j) : SpectrumAt (minor3 A) t (sumThree j) := by
  obtain ⟨C,hc,hC⟩ := h
  refine ⟨minor3 C,minor3_ne hc,?_⟩
  intro S T
  rw [← minor3_mul,sumThree_eq,← Finset.prod_pow_eq_pow_sum]
  simp only [minor3,of_apply,triCoord_eq,hC]
  exact det_mul_column (fun i => t ^ j (triLabels S i))
    (of fun i p => C (triLabels S i) (triLabels T p))

def twoList : Label → ℕ := ![0,1,0,1,0,0,0]
def fourList : Label → ℕ := ![0,1,2,3,0,2,0]
def sevenList : Label → ℕ := fun i => i.val

set_option maxHeartbeats 1500000 in
theorem cost_two : cost 2 1 (sumThree twoList) = 15 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem cost_four : cost 4 1 (sumThree fourList) = 51 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem cost_seven : cost 7 2 (sumThree sevenList) = 105 := by decide +kernel

end Septic.Ninety

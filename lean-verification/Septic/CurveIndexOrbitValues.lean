import Septic.CurveIndexOrdered

/-! Записка 04. §6. Действие (01)(23)(456) на 35 упорядоченных по возрастанию координатах. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm Threshold.Fano
open scoped Classical
variable {K : Type} [Field K] {c : Array3 K}
variable [CharZero K]

structure OrbitValues (c : Array3 K) : Prop where
  v013 : c 0 1 3 = c 0 1 2
  v015 : c 0 1 5 = c 0 1 4
  v016 : c 0 1 6 = c 0 1 4
  v025 : c 0 2 5 = c 0 2 4
  v026 : c 0 2 6 = c 0 2 4
  v035 : c 0 3 5 = c 0 3 4
  v036 : c 0 3 6 = c 0 3 4
  v046 : c 0 4 6 = -c 0 4 5
  v056 : c 0 5 6 = c 0 4 5
  v123 : c 1 2 3 = c 0 2 3
  v124 : c 1 2 4 = -c 0 3 4
  v125 : c 1 2 5 = -c 0 3 4
  v126 : c 1 2 6 = -c 0 3 4
  v134 : c 1 3 4 = -c 0 2 4
  v135 : c 1 3 5 = -c 0 2 4
  v136 : c 1 3 6 = -c 0 2 4
  v145 : c 1 4 5 = -c 0 4 5
  v146 : c 1 4 6 = c 0 4 5
  v156 : c 1 5 6 = -c 0 4 5
  v235 : c 2 3 5 = c 2 3 4
  v236 : c 2 3 6 = c 2 3 4
  v246 : c 2 4 6 = -c 2 4 5
  v256 : c 2 5 6 = c 2 4 5
  v345 : c 3 4 5 = -c 2 4 5
  v346 : c 3 4 6 = c 2 4 5
  v356 : c 3 5 6 = -c 2 4 5
  v456 : c 4 5 6 = 0

set_option maxHeartbeats 850000 in
theorem LocalSystem.orbit_values (h : LocalSystem c) : OrbitValues c := by
  have h456 : c 4 5 6 = 0 := by
    have he := h.flip 4 5 6
    change c 5 6 4 = -c 4 5 6 at he
    rw [h.toSignedArray.swap23 5 4 6,h.toSignedArray.swap12 4 5 6] at he
    rw [neg_neg] at he
    linear_combination he / 2
  have h013 : c 0 1 3 = c 0 1 2 := by
    have he := h.flip 0 1 2
    change c 1 0 3 = -c 0 1 2 at he
    rw [h.toSignedArray.swap12 0 1 3] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  have h015 : c 0 1 5 = c 0 1 4 := by
    have he := h.flip 0 1 4
    change c 1 0 5 = -c 0 1 4 at he
    rw [h.toSignedArray.swap12 0 1 5] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  have h123 : c 1 2 3 = c 0 2 3 := by
    have he := h.flip 0 2 3
    change c 1 3 2 = -c 0 2 3 at he
    rw [h.toSignedArray.swap23 1 2 3] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  have h125 : c 1 2 5 = -c 0 3 4 := by
    have he := h.flip 0 3 4
    change c 1 2 5 = -c 0 3 4 at he
    simpa only [neg_neg] using he
  have h135 : c 1 3 5 = -c 0 2 4 := by
    have he := h.flip 0 2 4
    change c 1 3 5 = -c 0 2 4 at he
    simpa only [neg_neg] using he
  have h156 : c 1 5 6 = -c 0 4 5 := by
    have he := h.flip 0 4 5
    change c 1 5 6 = -c 0 4 5 at he
    simpa only [neg_neg] using he
  have h235 : c 2 3 5 = c 2 3 4 := by
    have he := h.flip 2 3 4
    change c 3 2 5 = -c 2 3 4 at he
    rw [h.toSignedArray.swap12 2 3 5] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  have h356 : c 3 5 6 = -c 2 4 5 := by
    have he := h.flip 2 4 5
    change c 3 5 6 = -c 2 4 5 at he
    simpa only [neg_neg] using he
  have h016 : c 0 1 6 = c 0 1 4 := by
    have he := h.flip 0 1 5
    change c 1 0 6 = -c 0 1 5 at he
    rw [h.toSignedArray.swap12 0 1 6,h015] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  have h026 : c 0 2 6 = c 0 2 4 := by
    have he := h.flip 1 3 5
    change c 0 2 6 = -c 1 3 5 at he
    rw [h135] at he
    simpa only [neg_neg] using he
  have h036 : c 0 3 6 = c 0 3 4 := by
    have he := h.flip 1 2 5
    change c 0 3 6 = -c 1 2 5 at he
    rw [h125] at he
    simpa only [neg_neg] using he
  have h046 : c 0 4 6 = -c 0 4 5 := by
    have he := h.flip 1 5 6
    change c 0 6 4 = -c 1 5 6 at he
    rw [h.toSignedArray.swap23 0 4 6,h156] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  have h236 : c 2 3 6 = c 2 3 4 := by
    have he := h.flip 2 3 5
    change c 3 2 6 = -c 2 3 5 at he
    rw [h.toSignedArray.swap12 2 3 6,h235] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  have h246 : c 2 4 6 = -c 2 4 5 := by
    have he := h.flip 3 5 6
    change c 2 6 4 = -c 3 5 6 at he
    rw [h.toSignedArray.swap23 2 4 6,h356] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  have h124 : c 1 2 4 = -c 0 3 4 := by
    have he := h.flip 0 3 6
    change c 1 2 4 = -c 0 3 6 at he
    rw [h036] at he
    simpa only [neg_neg] using he
  have h134 : c 1 3 4 = -c 0 2 4 := by
    have he := h.flip 0 2 6
    change c 1 3 4 = -c 0 2 6 at he
    rw [h026] at he
    simpa only [neg_neg] using he
  have h145 : c 1 4 5 = -c 0 4 5 := by
    have he := h.flip 0 4 6
    change c 1 5 4 = -c 0 4 6 at he
    rw [h.toSignedArray.swap23 1 4 5,h046] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  have h345 : c 3 4 5 = -c 2 4 5 := by
    have he := h.flip 2 4 6
    change c 3 5 4 = -c 2 4 6 at he
    rw [h.toSignedArray.swap23 3 4 5,h246] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  have h025 : c 0 2 5 = c 0 2 4 := by
    have he := h.flip 1 3 4
    change c 0 2 5 = -c 1 3 4 at he
    rw [h134] at he
    simpa only [neg_neg] using he
  have h035 : c 0 3 5 = c 0 3 4 := by
    have he := h.flip 1 2 4
    change c 0 3 5 = -c 1 2 4 at he
    rw [h124] at he
    simpa only [neg_neg] using he
  have h056 : c 0 5 6 = c 0 4 5 := by
    have he := h.flip 1 4 5
    change c 0 5 6 = -c 1 4 5 at he
    rw [h145] at he
    simpa only [neg_neg] using he
  have h256 : c 2 5 6 = c 2 4 5 := by
    have he := h.flip 3 4 5
    change c 2 5 6 = -c 3 4 5 at he
    rw [h345] at he
    simpa only [neg_neg] using he
  have h126 : c 1 2 6 = -c 0 3 4 := by
    have he := h.flip 0 3 5
    change c 1 2 6 = -c 0 3 5 at he
    rw [h035] at he
    simpa only [neg_neg] using he
  have h136 : c 1 3 6 = -c 0 2 4 := by
    have he := h.flip 0 2 5
    change c 1 3 6 = -c 0 2 5 at he
    rw [h025] at he
    simpa only [neg_neg] using he
  have h146 : c 1 4 6 = c 0 4 5 := by
    have he := h.flip 0 5 6
    change c 1 6 4 = -c 0 5 6 at he
    rw [h.toSignedArray.swap23 1 4 6,h056] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  have h346 : c 3 4 6 = c 2 4 5 := by
    have he := h.flip 2 5 6
    change c 3 6 4 = -c 2 5 6 at he
    rw [h.toSignedArray.swap23 3 4 6,h256] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  exact ⟨h013,h015,h016,h025,h026,h035,h036,h046,h056,h123,h124,h125,h126,h134,h135,h136,h145,h146,h156,h235,h236,h246,h256,h345,h346,h356,h456⟩

end Septic.CurveIndex

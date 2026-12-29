import Septic.ThresholdCount

/-! Записка 53. Оценка 136. Исключение малых сигнатур линейными неравенствами. -/
namespace Septic.Threshold
open Finset
open scoped Classical

theorem Counts.rational {r b : ℤ} (hr : Counts r b)
    (hp : 5040 < r) (hb : b ≤ 380*(r-5040)+262080) : 5310 ≤ r := by
  obtain ⟨a,c,d,e,f,g,h₁,h₂⟩ := hr
  by_contra! h
  have hn : a+c+d+e+f+g = 3 := by
    by_cases h₃ : a+c+d+e+f+g ≤ 2
    · omega
    by_cases h₄ : c+d+e+f+g = 0
    · omega
    omega
  have ha : a ≤ 1 := by omega
  interval_cases a
  · have hc : c = 2 := by omega
    have hd : d = 1 := by omega
    omega
  · by_cases hc : c = 0
    · by_cases hd : d = 0
      · have he : e = 2 := by omega
        omega
      · omega
    · omega

theorem Counts.gap {r b : ℤ} {u v : ℕ} (hr : Counts r b) (hu : 2 ≤ u)
    (he : 2*(u:ℤ)-2 = 2520*(2*(v:ℤ)-2)+r)
    (hb : b ≤ 380*(2*(u:ℤ)-2)+262080) :
    v+136 ≤ u ∧ (v = 1 → v+630 ≤ u) ∧ (2 ≤ v → v+2519 ≤ u) := by
  have hp := hr.nonneg
  rcases Nat.eq_zero_or_pos v with h | h
  · have hl := hr.rational (by omega) (by omega)
    omega
  by_cases hv : v = 1
  · have hl := hr.pos (by omega)
    omega
  omega

end Septic.Threshold

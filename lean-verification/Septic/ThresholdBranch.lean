import Septic.ThresholdLocal
import Septic.ThresholdArithmetic

/-! Записка 53. Одновременная оценка вклада одного слоя в обе суммы. -/
namespace Septic.Threshold
open Finset
open scoped Classical

theorem weight_bound {X : Type} (R : Finset X) (I : X → Subgroup A7)
    {b : ℤ} (h : ∀ x ∈ R, b ≤ weight (I x)) :
    (R.card:ℤ)*b ≤ ∑ x ∈ R, weight (I x) := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h

theorem branch {X : Type} (R : Finset X) (I : X → Subgroup A7)
    {e : ℕ} (he : e ≤ 7) (hs : R.card * e = 2520)
    (hi : ∀ x ∈ R, Nat.card (I x) = e) :
    Counts (2520-(R.card:ℤ)) (∑ x ∈ R, weight (I x)) := by
  have hn := weight_bound R I (b:=0) (fun x _ => weight_nonneg (I x))
  rw [mul_zero] at hn
  interval_cases e
  · omega
  · rw [show (2520-(R.card:ℤ)) = 0 by omega]
    exact Counts.zero hn
  · have hb := weight_bound R I (b:=156) (fun x hx =>
      weight_prime (by decide : Nat.Prime 2) (hi x hx) score_two)
    refine ⟨1,0,0,0,0,0,?_,?_⟩ <;> omega
  · have hb := weight_bound R I (b:=112) (fun x hx =>
      weight_prime (by decide : Nat.Prime 3) (hi x hx) score_three)
    refine ⟨0,1,0,0,0,0,?_,?_⟩ <;> omega
  · have hb := weight_bound R I (b:=250) (fun x hx => weight_four (hi x hx))
    refine ⟨0,0,1,0,0,0,?_,?_⟩ <;> omega
  · have hb := weight_bound R I (b:=400) (fun x hx =>
      weight_prime (by decide : Nat.Prime 5) (hi x hx) score_five)
    refine ⟨0,0,0,1,0,0,?_,?_⟩ <;> omega
  · refine ⟨0,0,0,0,1,0,?_,?_⟩ <;> omega
  · refine ⟨0,0,0,0,0,1,?_,?_⟩ <;> omega

end Septic.Threshold

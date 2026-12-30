import Mathlib.FieldTheory.Galois.Basic

/-! Записка 58. §2. Определение наклона линейного роста по приращениям размерностей. -/
namespace Septic.Price


theorem compare_slope {a b C : ℕ} (h : ∀ t : ℕ, t*a ≤ t*b+C) : a ≤ b := by
  by_contra! h'
  have he := Nat.mul_le_mul_left (C+1) (show b+1 ≤ a from h')
  have hl := he.trans (h (C+1))
  rw [Nat.mul_add,Nat.mul_one] at hl
  omega

theorem slope {m d A B : ℕ} (f : ℕ → ℕ)
    (hu : ∀ t, f (t+1) ≤ m + f t) (hl : ∀ t, m + f t ≤ f (t+1))
    (ha : ∀ t, t*d ≤ f t + A) (hb : ∀ t, f t ≤ t*d + B) : d = m := by
  have he (t : ℕ) : f t = t*m + f 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [(hu t).antisymm (hl t),ih,Nat.succ_mul]
      omega
  apply le_antisymm
  · apply compare_slope (C:=f 0 + A)
    intro t
    rw [← add_assoc,← he]
    exact ha t
  apply compare_slope (C:=B)
  intro t
  exact (Nat.le_add_right (t*m) (f 0)).trans ((he t).symm.trans_le (hb t))

end Septic.Price

import Septic.PriceGenusRange

/-! Записка 58. §§5, 7. Сферические тройки при ограниченных порядках. -/
namespace Septic.Price
variable {b c a i j n g₀ : ℕ} {es : List ℕ}

private theorem triangle_first (hab : 2 ≤ a) (hai : a ≤ i) (hij : i ≤ j)
    (he : b/a + b/i + b/j = b + 2) : a = 2 ∧ i ≤ 3 := by
  have ha : a = 2 := by
    by_contra hn
    have hu : b/a ≤ b/3 := Nat.div_le_div_left (show 3 ≤ a by omega) (by decide)
    have hv : b/i ≤ b/3 := Nat.div_le_div_left (show 3 ≤ i by omega) (by decide)
    have hw : b/j ≤ b/3 := Nat.div_le_div_left (show 3 ≤ j by omega) (by decide)
    omega
  refine ⟨ha,?_⟩
  rw [ha] at he
  by_contra! h
  have hv : b/i ≤ b/4 := Nat.div_le_div_left h (by decide)
  have hw : b/j ≤ b/4 := Nat.div_le_div_left (show 4 ≤ j by omega) (by decide)
  omega

theorem spherical_triple (hb : 24 < b) (ha : 2 ≤ a) (hai : a ≤ i) (hij : i ≤ j)
    (hj : j ≤ 12) (da : a ∣ b) (di : i ∣ b) (dj : j ∣ b)
    (he : b/a + b/i + b/j = b + 2) :
    a = 2 ∧ i = 3 ∧ j = 5 ∧ b = 60 := by
  obtain ⟨rfl,hi⟩ := triangle_first ha hai hij he
  have h2 : i = 2 ∨ i = 3 := by omega
  rcases h2 with rfl|rfl
  · have hh := Nat.div_mul_cancel dj
    have hx : b/j = 2 := by omega
    rw [hx] at hh
    omega
  have h5 : j ≤ 5 := by
    by_contra! hn
    have hj' : b/j ≤ b/6 := Nat.div_le_div_left hn (by decide)
    omega
  have h : j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with rfl|rfl|rfl <;> omega

end Septic.Price

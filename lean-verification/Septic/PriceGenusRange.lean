import Septic.PriceSignatures

/-! Записка 58. §8. Сведение формулы Римана–Гурвица к трём или четырём точкам над прямой. -/
namespace Septic.Price
variable {b h r g g₀ d t : ℕ} {es os fs : List ℕ}

/-- Формула Римана–Гурвица без деления на два. -/
def RH (b g g₀ : ℕ) (es : List ℕ) :=
  2*g + 2*b = 2 + 2*b*g₀ + defects b es

theorem defects_bounds (b : ℕ) (he : ∀ e ∈ es, 2 ≤ e) :
    es.length * b ≤ 2*defects b es ∧ defects b es ≤ es.length * b := by
  induction es with
  | nil => simp [defects]
  | cons a l ih =>
    rw [List.forall_mem_cons] at he
    obtain ⟨hl,hr⟩ := ih he.2
    have hu : b/a ≤ b/2 := Nat.div_le_div_left he.1 (by decide)
    have hd : defects b (a::l) = b - b/a + defects b l := by simp [defects]
    have hx : b ≤ 2*(b-b/a) := by omega
    rw [hd,List.length_cons,Nat.succ_mul,Nat.mul_add,Nat.add_comm (l.length*b)]
    exact ⟨Nat.add_le_add hx hl,Nat.add_le_add (Nat.sub_le _ _) hr⟩

theorem genus_range (_hb : 0 < b) (hg : 2 ≤ g) (he : ∀ e ∈ es, 2 ≤ e)
    (hr : RH b g g₀ es) (hu : 4*g < 4+b) :
    g₀ = 0 ∧ (es.length = 3 ∨ es.length = 4) := by
  obtain ⟨hl,hm⟩ := defects_bounds b he
  unfold RH at hr
  have ht : es.length < 5 := by
    by_contra! h
    have := Nat.mul_le_mul_right b h
    omega
  have hz : g₀ = 0 := by
    by_contra hn
    by_cases h : 2 ≤ g₀
    · have := Nat.mul_le_mul_left (2*b) h
      omega
    rw [show g₀ = 1 by omega,mul_one] at hr
    by_cases h : 1 ≤ es.length
    · have := Nat.mul_le_mul_right b h
      omega
    rw [show es.length = 0 by omega,zero_mul] at hm
    omega
  rw [hz,mul_zero] at hr
  have hx : 2 < es.length := by
    by_contra! h
    have := Nat.mul_le_mul_right b h
    omega
  exact ⟨hz,by omega⟩

end Septic.Price

import Septic.CurveIndexFiveRows

/-! Записка 04. §5. Прямое исключение родов нуль и один из делимости и формулы Римана–Гурвица. -/
namespace Septic.CurveIndex
open Price
variable {m r g g₀ : ℕ} {es : List ℕ}

theorem defect_range (he : ∀ e ∈ es, e ∈ allowed) :
    1260 * es.length ≤ defects 2520 es ∧ defects 2520 es ≤ 2160 * es.length := by
  induction es with
  | nil => simp [defects]
  | cons a l ih =>
    rw [List.forall_mem_cons] at he
    have hh := ih he.2
    have ha := (show ∀ x ∈ allowed, 1260 ≤ 2520 - 2520/x ∧ 2520 - 2520/x ≤ 2160
      by decide) a he.1
    have hd : defects 2520 (a::l) = 2520 - 2520/a + defects 2520 l := by simp [defects]
    rw [hd,List.length_cons]
    omega

theorem small_lcm : ((shortLists allowed).all fun l => decide
    (5038 ≤ defects 2520 l ∧ defects 2520 l ≤ 5040 → joinOrders l ≤ 6)) = true := by
  decide +kernel

theorem two_le_genus (hp : 0 < m) (hm : m < 90)
    (he : ∀ e ∈ es, e ∈ allowed) (hd : 2520 ∣ m * joinOrders es)
    (hf : RH 2520 g g₀ es) : 2 ≤ g := by
  by_contra! h
  have hh := defect_range he
  unfold RH at hf
  have hx : joinOrders es ≤ 6 := by
    by_cases hz : es = []
    · rw [hz];decide
    have hl := List.length_pos_iff.mpr hz
    have h₀ : g₀ = 0 := by omega
    obtain ⟨fs,hs,hperm⟩ := short_complete he (by omega)
    rw [← joinOrders_perm hperm]
    have hc := List.all_eq_true.mp small_lcm fs hs
    simp only [decide_eq_true_eq,defects_perm _ hperm] at hc
    exact hc (by omega)
  have ht := Nat.pos_of_dvd_of_pos (all_orders he) (by decide)
  have hu := (Nat.le_of_dvd (Nat.mul_pos hp ht) hd).trans
    (Nat.mul_le_mul (show m ≤ 89 by omega) hx)
  omega

end Septic.CurveIndex

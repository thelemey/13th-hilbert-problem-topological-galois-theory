import Septic.PlaceOrder

/-! Записка 45, §§2–4. Кратность в слое и на диагонали
с поправками на полюса обеих функций. -/
namespace Septic
open scoped WithZero
variable {M : Type} [Field M] (v : Valuation M ℤᵐ⁰) {p q t : M}

noncomputable def poleOrder (p : M) : ℕ := (-placeOrder v p).toNat

noncomputable def diagonalOrder (p q : M) : ℤ :=
  placeOrder v (p-q) + poleOrder v p + poleOrder v q

theorem order_nonneg (hp : v p ≤ 1) : 0 ≤ placeOrder v p := by
  by_cases hn : p = 0
  · simp [hn,placeOrder]
  exact le_of_not_gt (fun he => hp.not_gt ((order_neg v hn).mp he))

theorem order_of_pole (hp : 1 < v p) : placeOrder v p < 0 := by
  have hn : p ≠ 0 := fun he => by simp [he] at hp
  exact (order_neg v hn).mpr hp

theorem fiber_order (ht : v t ≤ 1) :
    (fiberMult v p t : ℤ) = placeOrder v (t-p) + poleOrder v p := by
  unfold fiberMult poleOrder
  rcases le_or_gt (v p) 1 with hp|hp
  · have hh := order_nonneg v (v.map_sub_le ht hp)
    have he := order_nonneg v hp
    omega
  · have hu : v (t-p) = v p := by
      rw [v.map_sub_swap]
      apply v.map_eq_of_sub_lt
      rw [sub_right_comm,sub_self,zero_sub,v.map_neg]
      exact ht.trans_lt hp
    have hh : placeOrder v (t-p) = placeOrder v p := by rw [placeOrder,hu,placeOrder]
    have he := order_of_pole v hp
    omega

theorem diagonal_nonneg (hne : p ≠ q) : 0 ≤ diagonalOrder v p q := by
  have hn := val_ne_zero v (sub_ne_zero.mpr hne)
  have he (a : M) (h : v (p-q) ≤ v a) : -placeOrder v (p-q) ≤ poleOrder v a := by
    have ha : v a ≠ 0 := fun hh => hn ((h.trans hh.le).antisymm (WithZero.zero_le _))
    have hu := (WithZero.log_le_log hn ha).mpr h
    unfold poleOrder placeOrder
    omega
  unfold diagonalOrder
  rcases le_max_iff.mp (v.map_sub p q) with h|h
  · have hh := he p h
    omega
  · have hh := he q h
    omega

end Septic

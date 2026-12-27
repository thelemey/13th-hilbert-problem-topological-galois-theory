import Septic.PlacePole

/-! Записки 45–46. Сюръективные целочисленные нормирования
с вложенными кольцами целых совпадают. -/
namespace Septic
open scoped WithZero
variable {M : Type} [Field M] {v w : Valuation M ℤᵐ⁰} {x y : M}

theorem order_zpow (v : Valuation M ℤᵐ⁰) (x : M) (n : ℤ) :
    placeOrder v (x ^ n) = n * placeOrder v x := by
  have he : v (x^n) = v x ^ n := by
    cases n <;> simp [zpow_negSucc,v.map_inv,map_pow]
  rw [placeOrder,he,WithZero.log_zpow,zsmul_eq_mul,Int.cast_id,placeOrder,mul_neg]

theorem uniformizer_order (hv : Function.Surjective v) :
    ∃ π : M, π ≠ 0 ∧ placeOrder v π = 1 := by
  obtain ⟨π,hπ⟩ := hv (WithZero.exp (-1 : ℤ))
  exact ⟨π,fun he => WithZero.exp_ne_zero (hπ.symm.trans (by rw [he,map_zero])),
    by rw [placeOrder,hπ,WithZero.log_exp,neg_neg]⟩

theorem order_equal_val (hx : x ≠ 0) (hy : y ≠ 0)
    (he : placeOrder v x = placeOrder w y) : v x = w y := by
  unfold placeOrder at he
  rw [← WithZero.exp_log (val_ne_zero v hx),neg_inj.mp he,WithZero.exp_log (val_ne_zero w hy)]

theorem order_scale (hi : ∀ a, v a ≤ 1 → w a ≤ 1) {π : M}
    (hn : π ≠ 0) (hp : placeOrder v π = 1) (hx : x ≠ 0) :
    placeOrder w x = placeOrder w π * placeOrder v x := by
  have hm := zpow_ne_zero (placeOrder v x) hn
  have he : v x = v (π ^ placeOrder v x) :=
    order_equal_val hx hm (by rw [order_zpow,hp,mul_one])
  have hh {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) (he : v a = v b) :
      placeOrder w b ≤ placeOrder w a := by
    have hu := order_nonneg w (hi (a/b) (by rw [v.map_div,he,div_self (val_ne_zero v hb)]))
    rw [order_div w ha hb] at hu
    omega
  have ht := le_antisymm (hh hm hx he.symm) (hh hx hm he)
  rw [ht,order_zpow,mul_comm]

theorem normalized_unique (hv : Function.Surjective v) (hw : Function.Surjective w)
    (hi : ∀ a, v a ≤ 1 → w a ≤ 1) : v = w := by
  obtain ⟨π,hn,hp⟩ := uniformizer_order hv
  obtain ⟨u,hu,ho⟩ := uniformizer_order hw
  have hh := hi π ((order_pos _ hn).mp (by omega)).le
  have he := Int.eq_one_of_mul_eq_one_right (order_nonneg w hh)
    ((order_scale hi hn hp hu).symm.trans ho)
  apply Valuation.ext
  intro a
  by_cases ha : a = 0
  · rw [ha,map_zero,map_zero]
  exact order_equal_val ha ha (by rw [order_scale hi hn hp ha,he,one_mul])

end Septic

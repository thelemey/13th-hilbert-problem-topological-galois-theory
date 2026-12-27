import Septic.Uniformizer

/-! Записки 45–46. Локальная формула для порядка дифференциала
в характеристике нуль. Целая степень униформизатора охватывает как
нули, так и полюса. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {R : Subalgebra F M} {d : Derivation F M M} {π : M}

theorem val_one_of_order (hx : x ≠ 0) (ho : placeOrder v x = 0) : v x = 1 :=
  (order_equal_val (v := v) (w := v) hx one_ne_zero (ho.trans
    (order_of_unit v (map_one v)).symm)).trans (map_one v)

theorem uniformizer_factor (hp : UniformizerAt v π) (hx : x ≠ 0) :
    ∃ u, v u = 1 ∧ x = π ^ placeOrder v x * u := by
  have hn := zpow_ne_zero (placeOrder v x) hp.1
  refine ⟨x / π ^ placeOrder v x,val_one_of_order (div_ne_zero hx hn) ?_,(mul_div_cancel₀ _ hn).symm⟩
  rw [order_div v hx hn,order_zpow,hp.2,mul_one,sub_self]

theorem derivative_factor (d : Derivation F M M) {u : M} (hn : π ≠ 0) (n : ℤ) :
    d (π^n*u) = π^(n-1)*(π*d u + (u*(n:M))*d π) := by
  rw [d.leibniz,d.leibniz_zpow]
  simp only [smul_eq_mul,zsmul_eq_mul]
  have he : π^(n-1)*π = π^n := by rw [← zpow_add_one₀ hn,sub_add_cancel]
  rw [← he]
  ring

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hv : CurvePlace F v)
    (hp : UniformizerAt v π) (hd : d ≠ 0)
include h hv hp hd

theorem CurveField.derivative_unit {u : M} {n : ℤ} (hu : v u = 1) (hn : n ≠ 0) :
    v (π*d u + (u*(n:M))*d π) = v (d π) := by
  have hh := h.uniformizer_ne hv hp hd
  have h₀ : 0 < v (d π) := lt_of_le_of_ne (WithZero.zero_le _) (val_ne_zero v hh).symm
  have hc : v (n:M) = 1 := by
    apply val_one_of_order (Int.cast_ne_zero.mpr hn)
    simpa only [map_intCast] using hv.constant_order (n:F)
  have he : v (u*(n:M)*d π) = v (d π) := by rw [map_mul,map_mul,hc,hu,one_mul,one_mul]
  have ht : v (π*d u) < v (d π) := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (h.uniformizer_bound hv hp d hu.le)
      (WithZero.zero_le _)).trans_lt (mul_lt_of_lt_one_left h₀ hp.small)
  refine Eq.trans ?_ he
  apply v.map_eq_of_sub_lt
  rw [add_sub_cancel_right,he]
  exact ht

theorem CurveField.derivative_order (hx : placeOrder v x ≠ 0) :
    placeOrder v (d x) - placeOrder v (d π) = placeOrder v x - 1 := by
  have hn : x ≠ 0 := by rintro rfl; simp [placeOrder] at hx
  obtain ⟨u,hu,he⟩ := uniformizer_factor hp hn
  have hh := h.derivative_unit hv hp hd hu hx
  have hz : π*d u + u*(placeOrder v x : M)*d π ≠ 0 := fun h₀ =>
    val_ne_zero v (h.uniformizer_ne hv hp hd) (hh.symm.trans (by rw [h₀,map_zero]))
  have he' : placeOrder v (π*d u + u*(placeOrder v x : M)*d π) = placeOrder v (d π) := by
    rw [placeOrder,hh,placeOrder]
  conv_lhs => lhs; rw [he,derivative_factor d hp.1,order_mul v (zpow_ne_zero _ hp.1) hz,
    he',order_zpow,hp.2]
  ring

end Septic

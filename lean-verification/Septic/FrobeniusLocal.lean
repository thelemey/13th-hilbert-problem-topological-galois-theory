import Septic.FrobeniusExpansion
import Septic.RegularTrace

/-! Записка 54. §5. Оценка дифференцирования по униформизатору через несовпадение порядков слагаемых по модулю 17. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}

omit [CharP R 17] in
theorem p_order (v : Valuation R ℤᵐ⁰) (a : R) (n : ℕ) :
    placeOrder v (a^n) = (n:ℤ)*placeOrder v a := by
  simpa only [zpow_natCast] using order_zpow v a n

omit [CharP R 17] in
theorem digits_integral (hp : UniformizerAt v π) {b : ℕ → R}
    (hy : v (∑ i ∈ range 17, b i ^ 17 * π ^ i) ≤ 1) :
    ∀ i ∈ range 17, v (b i) ≤ 1 := by
  let f (i : ℕ) := b i ^ 17 * π ^ i
  have he (i) (hi : f i ≠ 0) : placeOrder v (f i) = 17*placeOrder v (b i) + i := by
    have hc : b i ^ 17 ≠ 0 := left_ne_zero_of_mul hi
    unfold f
    rw [order_mul v hc (pow_ne_zero i hp.1),p_order,p_order,hp.2]
    norm_num
  intro i hi
  by_contra! h
  have hb : b i ≠ 0 := fun hh => by simp [hh] at h
  have hf : f i ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hp.1)
  have hl : 1 < v (f i) := by
    apply (order_neg v hf).mp
    rw [he i hf]
    have hn := order_of_pole v h
    have hu := mem_range.mp hi
    omega
  obtain ⟨j,hj,hm⟩ := exists_max_image (range 17) (fun l => v (f l)) ⟨i,hi⟩
  have hh : 1 < v (f j) := hl.trans_le (hm i hi)
  have hn : v (f j) ≠ 0 := (zero_lt_one.trans hh).ne'
  have hj' : f j ≠ 0 := fun h => hn (by rw [h,map_zero])
  have hs : v (∑ i ∈ range 17, f i) = v (f j) := by
    apply v.map_sum_eq_of_lt hj hn
    intro l hl
    letI : DecidableEq ℕ := fun i j => Classical.propDecidable (i = j)
    obtain ⟨hl,hd⟩ := mem_sdiff.mp hl
    refine lt_of_le_of_ne (hm _ hl) fun h => hd (mem_singleton.mpr ?_)
    have hl' : f l ≠ 0 := fun hz => hn (h.symm.trans (by rw [hz,map_zero]))
    have ho : placeOrder v (f l) = placeOrder v (f j) := by rw [placeOrder,h,placeOrder]
    rw [he l hl',he j hj'] at ho
    have := mem_range.mp hl
    have := mem_range.mp hj
    omega
  exact hh.not_ge (hs.ge.trans hy)

theorem uniformizer_outside (k : Type) [Field k] [IsAlgClosed k] [Algebra k R]
    (hp : UniformizerAt v π) : π ∉ pBase k R := by
  intro hh
  obtain ⟨b,_,hb⟩ := mem_powers.mp hh
  have ho := hp.2
  rw [← hb,p_order] at ho
  norm_num at ho
  omega

theorem local_bound (h : CurveField k R) (hv : CurvePlace k v) (hp : UniformizerAt v π)
    (d : Derivation k R R) (hx : v x ≤ 1) : v (d x) ≤ v (d π) := by
  obtain ⟨b,hb⟩ := decomposition h (uniformizer_outside k hp) x
  rw [hb] at hx ⊢
  have hi := digits_integral hp hx
  rw [map_sum]
  apply v.map_sum_le
  intro i hi'
  have hc : v (i : R) ≤ 1 := by simpa only [map_natCast] using hv.2 (i:k)
  have ha : v (b i ^ 17) ≤ 1 := by rw [map_pow];exact pow_le_one₀ zero_le' (hi i hi')
  have hp' : v (π^(i-1)) ≤ 1 := by rw [map_pow];exact pow_le_one₀ zero_le' hp.small.le
  rw [d.leibniz,derivative_power,smul_zero,add_zero,d.leibniz_pow,
    nsmul_eq_mul,smul_eq_mul,smul_eq_mul]
  apply val_mul_bound ha
  first
  | exact val_mul_bound (val_mul_bound hc hp') le_rfl
  | exact val_mul_bound hc (val_mul_bound hp' le_rfl)

end Septic.Frobenius

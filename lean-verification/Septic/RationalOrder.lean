import Septic.GapTable

/-! Записка 45. Порядок любой рациональной функции от параметра
ненулевого порядка делится на порядок параметра. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}

open Polynomial

theorem single_order {ι : Type} {T : Finset ι} {f : ι → M}
    (hi : ∀ i ∈ T, ∀ j ∈ T, f i ≠ 0 → f j ≠ 0 →
      placeOrder v (f i) = placeOrder v (f j) → i = j)
    (hn : ∃ i ∈ T, f i ≠ 0) : ∃ j ∈ T, f j ≠ 0 ∧ v (∑ i ∈ T, f i) = v (f j) := by
  classical
  obtain ⟨i,hi',hn⟩ := hn
  obtain ⟨j,hj,hm⟩ := exists_max_image T (fun i => v (f i)) ⟨i,hi'⟩
  have hh : v (f j) ≠ 0 := fun he => val_ne_zero v hn
    (le_antisymm ((hm i hi').trans he.le) (WithZero.zero_le _))
  have hj' : f j ≠ 0 := fun he => hh (by rw [he,map_zero])
  refine ⟨j,hj,hj',v.map_sum_eq_of_lt hj hh ?_⟩
  intro l hl
  obtain ⟨hl,he⟩ := mem_sdiff.mp hl
  refine lt_of_le_of_ne (hm _ hl) fun h => he (mem_singleton.mpr (hi l hl j hj ?_ hj' ?_))
  · exact fun hz => hh (h.symm.trans (by rw [hz,map_zero]))
  · rw [placeOrder,h,placeOrder]

theorem CurvePlace.polynomial_order (hv : CurvePlace F v) (hx : placeOrder v x ≠ 0)
    (p : F[X]) (hp : aeval x p ≠ 0) :
    (placeOrder v x) ∣ placeOrder v (aeval x p) := by
  have hn : x ≠ 0 := by rintro rfl; simp [placeOrder] at hx
  let f (i : ℕ) := algebraMap F M (p.coeff i) * x^i
  let T := range (p.natDegree+1)
  have he : aeval x p = ∑ i ∈ T, f i := by rw [aeval_def,eval₂_eq_sum_range]
  have hh (i : ℕ) (hi : f i ≠ 0) : placeOrder v (f i) = (i:ℤ)*placeOrder v x := by
    have hc : algebraMap F M (p.coeff i) ≠ 0 := left_ne_zero_of_mul hi
    unfold f
    rw [order_mul v hc (pow_ne_zero i hn),hv.constant_order,zero_add]
    simpa only [zpow_natCast] using order_zpow v x i
  have hu : ∃ i ∈ T, f i ≠ 0 := by
    by_contra! hz
    exact hp (he.trans (sum_eq_zero hz))
  have hi (i) (_ : i ∈ T) (j) (_ : j ∈ T) (ha : f i ≠ 0) (hb : f j ≠ 0)
      (he : placeOrder v (f i) = placeOrder v (f j)) : i = j := by
    rw [hh i ha,hh j hb] at he
    exact Int.ofNat_injective (mul_right_cancel₀ hx he)
  obtain ⟨j,_,hj,hj'⟩ := single_order hi hu
  rw [he,show placeOrder v (∑ i ∈ T, f i) = placeOrder v (f j) by
    rw [placeOrder,hj',placeOrder],hh j hj]
  exact dvd_mul_left _ _

theorem CurvePlace.rational_order (hv : CurvePlace F v) (hx : placeOrder v x ≠ 0)
    {a : M} (ha : a ∈ F⟮x⟯) : (placeOrder v x) ∣ placeOrder v a := by
  by_cases hn : a = 0
  · simp [hn,placeOrder]
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff F a).mp ha
  have hp := (div_ne_zero_iff.mp hn).1
  have hq := (div_ne_zero_iff.mp hn).2
  rw [order_div v hp hq]
  exact dvd_sub (hv.polynomial_order hx p hp) (hv.polynomial_order hx q hq)

end Septic

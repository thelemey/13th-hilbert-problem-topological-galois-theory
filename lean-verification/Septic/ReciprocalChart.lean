import Septic.ChartCenter

/-! Записка 45. Инверсия относительно центра l, допустимая
при полюсах. Диагональная кратность и все кратности слоёв сохраняются. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}
    {l z a b : M}

def recipAt (l a : M) := (a-l)⁻¹

theorem recip_sub (ha : a-l ≠ 0) (hb : b-l ≠ 0) :
    recipAt l a - recipAt l b = -(a-b)/((a-l)*(b-l)) := by
  unfold recipAt
  field_simp
  ring

theorem recip_sep (ha : a-l ≠ 0) (hb : b-l ≠ 0) (he : a-b ≠ 0) :
    recipAt l a - recipAt l b ≠ 0 := by
  rw [recip_sub ha hb]
  exact div_ne_zero (neg_ne_zero.mpr he) (mul_ne_zero ha hb)

theorem recip_le (ha : 1 ≤ v (a-l)) : v (recipAt l a) ≤ 1 := by
  rw [recipAt,v.map_inv]
  exact inv_le_one_of_one_le₀ ha

theorem recip_order (hl : v l ≤ 1) (ha : 1 ≤ v (a-l)) (hb : 1 ≤ v (b-l)) (he : a-b ≠ 0) :
    placeOrder v (recipAt l a - recipAt l b) = diagonalOrder v a b := by
  have hn := chart_ne ha
  have hm := chart_ne hb
  rw [recip_sub hn hm,order_div v (neg_ne_zero.mpr he) (mul_ne_zero hn hm),order_mul v hn hm,
    center_order hl ha,center_order hl hb,diagonalOrder,
    show placeOrder v (-(a-b)) = placeOrder v (a-b) by rw [placeOrder,v.map_neg,placeOrder]]
  ring

theorem recip_mult (hl : v l ≤ 1) (ha : v a ≤ 1) (ha' : 1 ≤ v (a-l)) (hb : 1 ≤ v (b-l))
    (he : a-b ≠ 0) : fiberMult v (recipAt l b) (recipAt l a) = fiberMult v b a := by
  have hz : poleOrder v a = 0 := by
    have hh := order_nonneg v ha
    unfold poleOrder
    omega
  have hh := fiber_order v (p := b) ha
  unfold fiberMult
  rw [recip_order hl ha' hb he,diagonalOrder,hz,Nat.cast_zero,add_zero,← hh,Int.toNat_natCast]
  rfl

theorem recip_projective (ht : ∀ i, t i-l ≠ 0) :
    ProjectivePair t (recipAt l ∘ t) := by
  refine ⟨0,1,1,-l,by simp,fun i => ?_⟩
  simp only [Function.comp_apply,recipAt,one_mul,← sub_eq_add_neg,zero_mul,zero_add]
  exact mul_inv_cancel₀ (ht i)

end Septic

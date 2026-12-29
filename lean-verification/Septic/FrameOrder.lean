import Septic.ContactValues

/-! Записка 51. Локальная формула для знаменателя хорошей дробно-линейной замены. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}

structure Good (v : Valuation M ℤᵐ⁰) (a b c d : M) : Prop where
  ha : v a ≤ 1
  hb : v b ≤ 1
  hc : v c ≤ 1
  hd : v d ≤ 1
  det : v (a*d-b*c) = 1

theorem Good.ne (h : Good v a b c d) : a*d-b*c ≠ 0 :=
  fun he => zero_ne_one ((map_zero v).symm.trans ((congrArg v he).symm.trans h.det))

theorem Good.reverse (h : Good v a b c d) : Good v d (-b) (-c) a :=
  ⟨h.hd,by rw [v.map_neg];exact h.hb,by rw [v.map_neg];exact h.hc,h.ha,
    by rw [neg_mul_neg,mul_comm d];exact h.det⟩

theorem linear_lower (ha : v a ≤ 1) (hb : v b ≤ 1) (p : M) :
    -(poleOrder v p : ℤ) ≤ placeOrder v (a*p+b) := by
  rcases le_or_gt (v p) 1 with hp|hp
  · have hh := order_nonneg v (v.map_add_le (show v (a*p) ≤ 1 by
      rw [map_mul];exact mul_le_one₀ ha (WithZero.zero_le _) hp) hb)
    omega
  by_cases hn : a*p+b = 0
  · rw [hn,placeOrder,map_zero,WithZero.log_zero]
    omega
  have hh : v (a*p+b) ≤ v p := by
    refine v.map_add_le ?_ (hb.trans hp.le)
    rw [map_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (WithZero.zero_le (v p))
  have he := ord_anti hn (show p ≠ 0 by rintro rfl;simp at hp) hh
  unfold poleOrder
  omega

theorem Good.den (h : Good v a b c d) (he : (c*p+d)*q = a*p+b) : c*p+d ≠ 0 := by
  intro hn
  apply h.ne
  linear_combination c*he+(a-c*q)*hn

theorem Good.bound (h : Good v a b c d) (he : (c*p+d)*q = a*p+b) :
    (poleOrder v q : ℤ) ≤ poleOrder v p + placeOrder v (c*p+d) := by
  have hd := linear_lower h.hc h.hd p
  by_cases hq : q = 0
  · simp [hq,poleOrder,placeOrder] at *
    omega
  have hb := linear_lower h.ha h.hb p
  rw [← he,order_mul v (h.den he) hq] at hb
  unfold poleOrder at *
  omega

theorem Good.poles (h : Good v a b c d) (he : (c*p+d)*q = a*p+b) :
    (poleOrder v q : ℤ) = poleOrder v p + placeOrder v (c*p+d) := by
  have hr : (-c*q+a)*p = d*q+ -b := by linear_combination -he
  have hh : (c*p+d)*(-c*q+a) = a*d-b*c := by linear_combination -c*he
  have hu := order_of_unit v h.det
  rw [← hh,order_mul v (h.den he) (h.reverse.den hr)] at hu
  have hf := h.reverse.bound hr
  have hg := h.bound he
  omega

end Septic.Parameters

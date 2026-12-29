import Septic.HessianMoments

/-! Записки 47 и 49. При дифференцировании первого моментного
равенства вклад движения полюса уничтожается вторым равенством.
Свободное движение каждой метки исключает кратный корень. -/
namespace Septic
open Finset
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {x w : Label → M} {z : M}

theorem Balanced.direction (h : Balanced w) (d : Derivation k M M) (j : Label)
    (hw : ∀ i, d (w i) = (if i = j then w i^2 else 0) - w i^2*d z) (hn : w j ≠ 0) :
    7*w j = ∑ i, w i := by
  let s := ∑ i, w i
  have hs : d s = w j^2-(∑ i, w i^2)*d z := by
    simp [s,map_sum,hw,sum_sub_distrib,sum_mul]
  have ht : d (∑ i, w i^2) = 2*w j^3-2*(∑ i, w i^3)*d z := by
    have hh (i : Label) : d (w i^2) = (if i = j then 2*w i^3 else 0)-2*w i^3*d z := by
      rw [d.leibniz_pow,hw]
      by_cases he : i = j <;> simp [he,smul_eq_mul] <;> ring
    simp [map_sum,hh,sum_sub_distrib,sum_mul,mul_sum]
  have he : 7*d (∑ i, w i^2) = 2*s*d s := by
    have hr := congrArg d h.1
    change d (7*(∑ i, w i^2)) = d (s^2) at hr
    rw [← Nat.cast_ofNat (n := 7),← nsmul_eq_mul,map_nsmul,d.leibniz_pow] at hr
    simpa [nsmul_eq_mul,smul_eq_mul,mul_assoc] using hr
  rw [hs,ht] at he
  have h₂ : 7*(∑ i, w i^2) = s^2 := h.1
  have h₃ : 49*(∑ i, w i^3) = s^3 := h.2
  change 7*w j = s
  apply mul_left_cancel₀ (mul_ne_zero (show (7:M) ≠ 0 by norm_num) (pow_ne_zero 2 hn))
  linear_combination 7*he/2 + d z*h₃ - s*d z*h₂

theorem independent_no_finite_double (hi : AlgebraicIndependent k x) (z : M) :
    ¬ HessianDouble (sevenPolynomial x) (some z) := by
  intro he
  obtain ⟨hn,hb⟩ := finite_balanced he
  obtain ⟨d,hd⟩ := coordinates_of_independent hi
  let w := fun i => (z-x i)⁻¹
  have hh (j) : 7*w j = ∑ i, w i := by
    refine hb.direction (z := z) (d j) j ?_ (inv_ne_zero (hn j))
    intro i
    rw [(d j).leibniz_inv,map_sub,hd]
    by_cases h : i = j <;> simp [h,smul_eq_mul]
    ring
  have h₀ : w 0 = w 1 := mul_left_cancel₀ (show (7:M) ≠ 0 by norm_num)
    ((hh 0).trans (hh 1).symm)
  exact (by decide : (0:Label) ≠ 1) (hi.injective (sub_right_inj.mp (inv_inj.mp h₀)))

end Septic

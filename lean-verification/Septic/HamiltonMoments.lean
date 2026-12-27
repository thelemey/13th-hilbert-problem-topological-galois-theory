import Septic.HamiltonPoints

/-! Записка 44, §2. Устранение сдвига и масштаба из трёх
гамильтоновых условий. Остаются два уравнения на моменты. -/
namespace Septic
open Finset
variable {M : Type} [Field M] [CharZero M]

theorem affine_moments (u : Label → M) {a b : M} (hb : b ≠ 0)
    (h : Hamilton (fun i => a+b*u i)) :
    7*(∑ i, u i^2) = (∑ i, u i)^2 ∧ 49*(∑ i, u i^3) = (∑ i, u i)^3 := by
  let s := ∑ i, u i
  obtain ⟨h₁,h₂,h₃⟩ := h
  have ha : 7*a + b*s = 0 := by
    simpa [sum_add_distrib,← mul_sum,Label,s] using h₁
  have he (i : Label) : b*(7*u i-s) = 7*(a+b*u i) := by
    linear_combination -ha
  have zero (n : ℕ) (hz : ∑ i, (a+b*u i)^n = 0) : ∑ i, (7*u i-s)^n = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero n hb)
    rw [mul_sum]
    simp only [← mul_pow,he]
    simp only [mul_pow,← mul_sum,hz,mul_zero]
  have hs : 7*(∑ i, u i^2) = s^2 := by
    have hh := zero 2 h₂
    have hf (i : Label) : (7*u i-s)^2 = 49*u i^2 - 14*s*u i+s^2 := by ring
    simp only [hf,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
      nsmul_eq_mul,show Fintype.card Label = 7 from rfl,Nat.cast_ofNat] at hh
    change 49*(∑ i, u i^2) - 14*s*s+7*s^2 = 0 at hh
    linear_combination hh / 7
  refine ⟨hs,?_⟩
  have hh := zero 3 h₃
  have hf (i : Label) : (7*u i-s)^3 = 343*u i^3 - 147*s*u i^2 + 21*s^2*u i-s^3 := by ring
  simp only [hf,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    nsmul_eq_mul,show Fintype.card Label = 7 from rfl,Nat.cast_ofNat] at hh
  change 343*(∑ i, u i^3) - 147*s*(∑ i, u i^2) + 21*s^2*s - 7*s^3 = 0 at hh
  change _ = s^3
  linear_combination hh / 7 + 3*s*hs

end Septic

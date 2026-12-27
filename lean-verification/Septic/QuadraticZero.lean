import Septic.MovingFraction

/-! Записка 43, §4. Константа и линейная функция не могут
компенсировать квадратичный столбец на трёх различных метках. -/
namespace Septic
variable {M : Type} [Field M] {t : Label → M}

theorem quadratic_zero (hi : Function.Injective t) {U V W : M}
    (h : ∀ i, U + V*t i + W*t i^2 = 0) : U = 0 ∧ V = 0 ∧ W = 0 := by
  have hd (i j : Label) (hij : i ≠ j) : V + W*(t i+t j) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr (hi.ne hij))
    linear_combination h i - h j
  have hw : W = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (hi.ne (by decide : (1 : Label) ≠ 2)))
    linear_combination hd 0 1 (by decide) - hd 0 2 (by decide)
  have hv : V = 0 := by simpa [hw] using hd 0 1 (by decide)
  exact ⟨by simpa [hw,hv] using h 0,hv,hw⟩

theorem moving_zero [CharZero M] (hi : Function.Injective t) {p q u v B : M}
    (hne : p - q ≠ 0)
    (h : ∀ i, 0 = 2*(t i-q)*u - 2*(t i-p)*v + B*(t i-p)*(t i-q)) :
    u = 0 ∧ v = 0 := by
  have he (i : Label) : (-2*q*u + 2*p*v + B*p*q) +
      (2*u-2*v-B*(p+q))*t i + B*t i^2 = 0 := by
    linear_combination -(h i)
  obtain ⟨h₀,h₁,h₂⟩ := quadratic_zero hi he
  have hu : u = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero (two_ne_zero : (2 : M) ≠ 0) hne)
    linear_combination h₀ + p * h₁ + p^2 * h₂
  exact ⟨hu, by
    apply (mul_eq_zero.mp _).resolve_left (two_ne_zero : (2 : M) ≠ 0)
    linear_combination 2 * hu - h₁ - (p+q) * h₂⟩

end Septic

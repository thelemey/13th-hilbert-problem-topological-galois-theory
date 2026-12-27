import Septic.HamiltonPole
import Septic.RepeatedPoint

/-! Записка 44, §3. Разбор полюса допустимой координаты с сохранением
уравнений на моменты, в том числе для семёрок с совпадениями. -/
namespace Septic
open Finset
variable {M : Type} [Field M] {s : Finset Label} {x : Label → M} {v : M}

theorem Centered.scale (h : Centered x) (q : M) : Centered (fun i => q*x i) := by
  simp only [Centered,mul_pow,← mul_sum]
  constructor
  · rw [mul_left_comm,h.1]
  · rw [mul_left_comm,h.2]

omit [Field M] in
theorem repeated_map (s : Finset Label) (x : Label → M) (v : M) (f : M → M) :
    (fun i => f (repeated s x v i)) = repeated s (fun i => f (x i)) (f v) := by
  funext i
  simp only [repeated,apply_ite f]

theorem moving_pole [CharZero M] (h : Hamiltonian (repeated s x v)) :
    Centered (repeated s x v) ∨ ∃ z, (∀ i ∈ s, z-x i ≠ 0) ∧
      Centered (repeated s (fun i => (z-x i)⁻¹) (z-v)⁻¹) := by
  obtain ⟨_,a,b,c,d,hd,hn,h,_⟩ := h
  by_cases hc : c = 0
  · subst c
    have hm : a*d ≠ 0 := by simpa using hd
    have he (y : Label → M) : fractional a b 0 d ∘ y = fun i => b/d+(a/d)*y i := by
      funext i; simp [fractional,div_eq_mul_inv]; ring
    rw [he] at h
    exact .inl (affine_moments _ (div_ne_zero (left_ne_zero_of_mul hm)
      (right_ne_zero_of_mul hm)) h)
  · have he := fun i => finite_expansion (a := a) (b := b) hc (hn i)
    have hx : fractional a b c d ∘ repeated s x v =
        fun i => a/c + ((a*d-b*c)/c^2)*(-d/c-repeated s x v i)⁻¹ := funext fun i => (he i).2
    rw [hx] at h
    refine .inr ⟨-d/c,fun i hi => ?_,?_⟩
    · simpa only [repeated,if_pos hi] using (he i).1
    · rw [← repeated_map s x v (fun t => (-d/c-t)⁻¹)]
      exact affine_moments _ (div_ne_zero hd (pow_ne_zero _ hc)) h

end Septic

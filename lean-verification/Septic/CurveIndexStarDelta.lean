import Septic.VandermondeSign

/-! Записка 04. §7. Вес определителя при одновременном масштабировании семи координат. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {x : Label → k} {g : A7} {t : k}

theorem scale_delta (x : Label → k) (t : k) :
    delta (fun i => t * x i) = t^21 * delta x := by
  have he : Matrix.vandermonde (fun i => t * x i) =
      Matrix.of (fun i j : Label => t ^ j.val * Matrix.vandermonde x i j) := by
    ext i j
    simp [Matrix.vandermonde_apply,mul_pow]
  unfold delta
  rw [he,Matrix.det_mul_row (fun j : Label => t^j.val),prod_pow_eq_pow_sum,
    show ∑ j : Label, j.val = 21 by decide]

theorem even_scale [CharZero k] (hi : Function.Injective x) (p : Perm Label)
    (hp : ∀ i, x (p i) = t * x i) : p ∈ A7 ↔ t ^ 21 = 1 := by
  rw [← delta_fixed_iff hi p,show x ∘ p = fun i => t*x i from funext hp,scale_delta]
  exact ⟨fun h => mul_right_cancel₀ (delta_ne_zero hi) (h.trans (one_mul _).symm),
    fun h => by rw [h,one_mul]⟩

end Septic.CurveIndex

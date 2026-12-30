import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-! Записка 48, §3. Специализируем v на двух строках с метками x,y
и ставим их последними. Остальные пять меток задаёт u.
В первых пяти столбцах выносим из каждой оставшейся строки uᵢ⁻¹. -/
namespace Septic.SignMinor
open Matrix Equiv

variable {K : Type} [Field K]

def five (t : K) (j : Fin 5) : K := t⁻¹ * t ^ j.val

theorem entries {t : K} (ht : t ≠ 0) :
    five t 0 = t⁻¹ ∧ five t 1 = 1 ∧ five t 2 = t ∧
    five t 3 = t^2 ∧ five t 4 = t^3 := by
  change t⁻¹ * t^0 = t⁻¹ ∧ t⁻¹ * t^1 = 1 ∧ t⁻¹ * t^2 = t ∧
    t⁻¹ * t^3 = t^2 ∧ t⁻¹ * t^4 = t^3
  have peel (n : ℕ) : t⁻¹ * t^(n+1) = t^n := by
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  exact ⟨by rw [pow_zero, mul_one], (peel 0).trans (pow_zero _),
    (peel 1).trans (pow_one _), peel 2, peel 3⟩

def block (u : Fin 5 → K) (x y s t : K) : Matrix (Fin 5 ⊕ Fin 2) (Fin 5 ⊕ Fin 2) K :=
  fromBlocks (Matrix.of fun i => five (u i)) 0
    (Matrix.of fun i : Fin 2 => five (![x, y] i))
    !![s, x^2*s; t, y^2*t]

def coeff (u : Fin 5 → K) (x y : K) : K :=
  (y^2 - x^2) * (∏ k, (u k)⁻¹) * (vandermonde u).det

theorem specialized (u : Fin 5 → K) (x y s t : K) :
    (block u x y s t).det = s * t * coeff u x y := by
  have h : (Matrix.of fun i => five (u i)) =
      (Matrix.of fun i j : Fin 5 => (u i)⁻¹ * vandermonde u i j) := by
    ext i j
    simp only [Matrix.of_apply, five, vandermonde_apply]
  unfold block coeff
  rw [det_fromBlocks_zero₁₂, h, det_mul_column (fun i => (u i)⁻¹) (vandermonde u),
    det_fin_two_of]
  ring

theorem reordered (σ : Perm (Fin 5 ⊕ Fin 2)) (u : Fin 5 → K) (x y s t : K) :
    ((block u x y s t).submatrix σ id).det =
      Perm.sign σ * (s * t * coeff u x y) := by
  rw [det_permute, specialized]

theorem nonzero {u : Fin 5 → K} {x y : K} (hu : ∀ i, u i ≠ 0)
    (hi : Function.Injective u) (hd : y^2 ≠ x^2) : coeff u x y ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hd)
    (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hu i)))
    (det_vandermonde_ne_zero_iff.mpr hi)

-- При исключении только i вместо i и j появляется лишний множитель y⁻¹.
-- Даже разрешая смену знака, получаем необходимое ограничение на y.
theorem extra_factor {c y : K} (hc : c ≠ 0)
    (he : c = c * y⁻¹ ∨ c = -(c * y⁻¹)) : y^2 = 1 := by
  have hs : c^2 = (c * y⁻¹)^2 := by
    rcases he with h | h
    · exact congrArg (fun z => z^2) h
    · exact (congrArg (fun z => z^2) h).trans (neg_sq _)
  rw [mul_pow, inv_pow] at hs
  have h : (y^2)⁻¹ = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hc) (hs.symm.trans (mul_one _).symm)
  exact inv_eq_one.mp h

end Septic.SignMinor

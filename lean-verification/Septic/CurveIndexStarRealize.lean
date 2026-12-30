import Septic.CurveIndexStarNewton
import Septic.CurveIndexStarRotations

/-! Записка 04. §7. Реализация всех допустимых скаляров перестановками семи меток. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {x : Label → k} {g : A7} {t : k}
open Cost Polynomial
variable [CharZero k]

theorem Star.matching (h : Star x) (hi : Function.Injective x) (ht : t^21 = 1)
    (hu : (∑ i, x i ^ 6) = 0 ∨ t^6 = 1)
    (hv : (∑ i, x i ^ 7) = 0 ∨ t^7 = 1) :
    ∃ g : A7, Scales x g t := by
  have hn : t ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 21 ≠ 0)] at ht
    exact zero_ne_one ht
  have hj : Function.Injective (fun i => t * x i) :=
    fun _ _ he => hi (mul_left_cancel₀ hn he)
  have he (j : Fin 7) :
      ∑ i, (t*x i) ^ (j.val+1) = ∑ i, x i ^ (j.val+1) := by
    simp only [mul_pow,← mul_sum]
    by_cases h₅ : j.val < 5
    · have h₀ : ∑ i, x i ^ (j.val+1) = 0 := h.moments ⟨j.val,h₅⟩
      rw [h₀,mul_zero]
    rcases (by omega : j.val+1 = 6 ∨ j.val+1 = 7) with h₆|h₇
    · rw [h₆]
      rcases hu with hu|hu
      · rw [hu,mul_zero]
      rw [hu,one_mul]
    rw [h₇]
    rcases hv with hv|hv
    · rw [hv,mul_zero]
    rw [hv,one_mul]
  obtain ⟨p,hp⟩ := label_moments (y:=x) hj he
  exact ⟨⟨p,(even_scale hi p hp).mpr ht⟩,hp⟩

theorem Star.realize (h : Star x) (ht : t ^ rotationOrder x = 1) :
    ∃ g : A7, Scales x g t := by
  unfold rotationOrder at ht
  split at ht
  · next hs =>
      exact h.matching (h.sixth hs).1 (by rw [show 21 = 7*3 from rfl,pow_mul,ht,one_pow])
        (Or.inl hs) (Or.inr ht)
  split at ht
  · next hz =>
      exact h.matching (h.with_zero hz) (by rw [show 21 = 3*7 from rfl,pow_mul,ht,one_pow])
        (Or.inr (by rw [show 6 = 3*2 from rfl,pow_mul,ht,one_pow]))
        (Or.inl (h.seventh_zero.mpr hz))
  rw [pow_one] at ht
  subst t
  exact ⟨1,fun i => (one_mul _).symm⟩

end Septic.CurveIndex

import Septic.CurveIndexStarPoint
import Septic.CurveIndexStarDelta

/-! Записка 04. §7. Три случая для скалярного характера стабилизатора. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {x : Label → k} {g : A7} {t : k}

theorem Scales.seven (ht : Scales x g t) (hn : ∀ i, x i ≠ 0) : t^7 = 1 := by
  have he := Equiv.prod_comp g.val x
  simp only [show ∀ i, x (g.val i) = t * x i from ht,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at he
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr (fun i _ => hn i)) (he.trans (one_mul _).symm)

theorem Scales.six (ht : Scales x g t) (hs : ∑ i, x i ^ 6 ≠ 0) : t^6 = 1 := by
  have he := Equiv.sum_comp g.val (fun i => x i ^ 6)
  simp only [show ∀ i, x (g.val i) = t * x i from ht,mul_pow,← mul_sum] at he
  exact mul_right_cancel₀ hs (he.trans (one_mul _).symm)

variable [CharZero k]

theorem Star.trivial (h : Star x) (ht : Scales x g t)
    (hn : ∀ i, x i ≠ 0) (hs : ∑ i, x i ^ 6 ≠ 0) : g = 1 := by
  have he := ht.seven hn
  rw [pow_succ,ht.six hs,one_mul] at he
  exact h.kernel (he ▸ ht)

theorem Star.three (h : Star x) (ht : Scales x g t) (hz : ∃ i, x i = 0) : t^3 = 1 := by
  have hh := (even_scale (h.with_zero hz) g.val ht).mp g.property
  have hs : ∑ i, x i ^ 6 ≠ 0 := by
    intro he
    obtain ⟨i,hi⟩ := hz
    exact (h.sixth he).2 i hi
  rw [show 21 = 6 * 3 + 3 from rfl,pow_add,pow_mul,ht.six hs,one_pow,one_mul] at hh
  exact hh

noncomputable def rotationOrder (x : Label → k) : ℕ :=
  if ∑ i, x i^6 = 0 then 7 else if ∃ i, x i = 0 then 3 else 1

theorem Star.rotation (h : Star x) (ht : Scales x g t) : t^rotationOrder x = 1 := by
  unfold rotationOrder
  split
  · next hs => exact ht.seven (h.sixth hs).2
  next hs =>
    split
    · next hz => exact h.three ht hz
    next hz =>
      rw [pow_one]
      have he := h.trivial ht (not_exists.mp hz) hs
      subst g
      exact h.scalar_unique ht (fun i => (one_mul _).symm)

end Septic.CurveIndex

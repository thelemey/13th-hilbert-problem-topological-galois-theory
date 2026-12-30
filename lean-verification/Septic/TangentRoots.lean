import Septic.TangentCritical
import Septic.ShiftEvaluation

/-! Записка 61, §3. Все семь скоростей существуют и дают неподвижные значения. -/
namespace Septic.TangentExample
open Polynomial
variable {M : Type} [Field M] {a b c w : M} {x : Fin 7 → M}

theorem simple (hi : Function.Injective x) (hx : ∀ i, eval (x i) (f a b c) = 0)
    (i : Fin 7) : eval (x i) (derivative (f a b c)) ≠ 0 := by
  intro hd
  have hn : (f a b c).natDegree = 7 := by unfold f; compute_degree!
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot (f a b c) (x i) from hx i)
  rw [hq] at hn hd
  have hne : q ≠ 0 := by
    intro he
    simp [he] at hn
  rw [natDegree_mul (X_sub_C_ne_zero _) hne,natDegree_X_sub_C] at hn
  apply hne
  apply InputShift.seven_zeros hi (by omega)
  intro j
  by_cases h : j = i
  · subst j
    simpa [derivative_mul] using hd
  have he := hx j
  rw [hq,eval_mul,eval_sub,eval_X,eval_C] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hi.ne h))

theorem all_stationary [CharZero M] (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) (f a b c) = 0) (hw : eval w (R (f a b c)) = 0) :
    ∃ u : Fin 7 → M, ∀ i,
      eval (x i) (X*S a b c w) + eval (x i) (derivative (f a b c))*u i = 0 ∧
      eval (x i) (X^2) + eval (x i) (derivative (P w))*u i = 0 := by
  let u := fun i => -eval (x i) (X*S a b c w) / eval (x i) (derivative (f a b c))
  refine ⟨u,fun i => ?_⟩
  have hs := simple hi hx i
  have he : eval (x i) (X*S a b c w) + eval (x i) (derivative (f a b c))*u i = 0 := by
    dsimp [u]
    rw [mul_div_cancel₀ _ hs,add_neg_cancel]
  exact ⟨he,stationary hw (hx i) hs he⟩

end Septic.TangentExample

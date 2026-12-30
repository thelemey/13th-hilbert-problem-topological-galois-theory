import Septic.MotionsCritical

/-! Записка 61. §5. Первые производные критических значений по коэффициентам в порядке от старшего к младшему. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}

namespace Family
variable [CharZero M] (h : Family k n m f)
include h

theorem ordered_partials : ∃ d : Fin m → Derivation k M M,
    (∀ i j, d j (parameters f m i.rev) = if i = j then 1 else 0) ∧
    ∀ j, diff (d j) f = X^(m-j.val) := by
  obtain ⟨d,hd⟩ := coordinates_of_independent h.basis.1
  refine ⟨d ∘ Fin.rev,?_,?_⟩
  · intro i j
    simp only [Function.comp_apply,hd,Fin.rev_injective.eq_iff]
  intro j
  ext i
  rw [coeff_diff,coeff_X_pow]
  cases i with
  | zero => rw [h.base,Derivation.map_one_eq_zero,if_neg (by omega)]
  | succ i =>
    by_cases hi : i < m
    · change d j.rev (parameters f m ⟨i,hi⟩) = _
      rw [hd]
      simp only [Fin.ext_iff,Fin.val_rev]
      split_ifs <;> first | rfl | omega
    rw [h.top (i+1) (by omega),if_neg (show i+1 ≠ m-j.val by omega)]
    split <;> simp

theorem speed_matrix {w : Fin m → M} (hw : ∀ i, (critical n f).IsRoot (w i)) :
    ∃ d : Fin m → Derivation k M M,
      (∀ i j, d j (parameters f m i.rev) = if i = j then 1 else 0) ∧
      ∀ i j, d j (target n f (w i)) = (w i)⁻¹ ^ (n-m+j.val) := by
  obtain ⟨d,hd,he⟩ := h.ordered_partials
  refine ⟨d,hd,fun i j => ?_⟩
  have hn := h.critical_ne (hw i)
  rw [speed _ (hw i) hn,he,eval_pow,eval_X,inv_pow,← one_div,div_eq_div_iff
    (pow_ne_zero _ hn) (pow_ne_zero _ hn),one_mul,← pow_add]
  rw [show m-j.val+(n-m+j.val)=n by have := h.lt;omega]

end Family

end Septic.Motions

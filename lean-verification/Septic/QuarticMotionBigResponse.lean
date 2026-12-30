import Septic.QuarticMotionBlockTransfer
import Septic.QuarticMotionLeading

/-! Записка 62. §§6,8. Подъём независимости из двух проекций к первым приращениям. -/
namespace Septic.QuarticMotion
open Equiv Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y : Label → M} {i j : Label}
variable {k : Type} [Field k] [Algebra k M]

open Polynomial

theorem cubic_deriv (t : Label → k) (D : Derivation k M M) (z : Fin 3 → M) :
    cubicDifference (algebraMap k M ∘ t) (D ∘ z) =
      D ∘ cubicDifference (algebraMap k M ∘ t) z := by
  funext l
  have he (a : k) : cubic (D ∘ z) (algebraMap k M a) = D (cubic z (algebraMap k M a)) := by
    simp [cubic,← map_pow,Derivation.leibniz,smul_eq_mul,mul_comm]
  change cubic (D ∘ z) (algebraMap k M (t l)) - cubic (D ∘ z) (algebraMap k M (t 0)) = _
  rw [he,he,← map_sub]
  rfl

noncomputable def scaleEntries (s : Label → M) : (Label → M) →ₗ[M] (Label → M) where
  toFun z i := z i * s i
  map_add' x y := by funext l;exact add_mul _ _ _
  map_smul' a x := by funext l;exact mul_assoc _ _ _

theorem entries_deriv (s : Label → k) (D : Derivation k M M) (z : Label → M) :
    scaleEntries (algebraMap k M ∘ s) (D ∘ z) =
      D ∘ scaleEntries (algebraMap k M ∘ s) z := by
  ext l
  simp [scaleEntries,Derivation.leibniz,smul_eq_mul,mul_comm]

variable [CharZero M]

theorem big_response {t : Label → k} {a b c : k} {d : Label → M} {p : Fin 3 → M}
    (hd : BlockSums (algebraMap k M ∘ t) d)
    (hy : y = response (algebraMap k M ∘ t) d
      (algebraMap k M a) (algebraMap k M b) (algebraMap k M c) p)
    (h : Big k (outerPart (algebraMap k M ∘ t) y) ∧
      Big k (innerPart (algebraMap k M ∘ t) y)) : Big k p ∧ Big k d := by
  subst y
  let r := algebraMap k M
  obtain ⟨hi,ho⟩ := projections hd (r a) (r b) (r c) p
  let s (l : Label) := eval (t l) (derivative (quartic a b c))
  constructor
  · apply Big.before (cubicDifference (r ∘ t)) (cubic_deriv t)
    convert h.1 using 1
    funext l
    rw [outer_value,ho]
    rfl
  apply Big.before (scaleEntries (r ∘ s)) (entries_deriv s)
  convert h.2 using 1
  rw [hi]
  funext l
  change d l * r (eval (t l) (derivative (quartic a b c))) =
    d l * eval (r (t l)) (derivative (quartic (r a) (r b) (r c)))
  simp [quartic_derivative,map_ofNat]

end Septic.QuarticMotion

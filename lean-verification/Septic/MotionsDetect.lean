import Septic.MotionsSimple
import Septic.MotionsNoPole

/-! Записка 61. §5. Обнуление движения критических значений определяет нулевое направление. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable [CharZero M] {w : M}

open IntermediateField
open scoped IntermediateField

omit [CharZero M] in
theorem simple_divides [IsAlgClosed M] (hp : P ≠ 0)
    (hs : ∀ a, P.IsRoot a → P.rootMultiplicity a = 1)
    (hq : ∀ a, P.IsRoot a → Q.IsRoot a) : P ∣ Q := by
  by_cases hn : Q = 0
  · rw [hn]; exact dvd_zero _
  apply (IsAlgClosed.splits P).dvd_of_roots_le_roots hp
  apply Multiset.le_iff_count.mpr
  intro a
  rw [count_roots,count_roots]
  by_cases ha : P.IsRoot a
  · rw [hs a ha]
    exact (rootMultiplicity_pos hn).mpr (hq a ha)
  rw [rootMultiplicity_eq_zero ha]
  exact Nat.zero_le _

namespace Family
variable (h : Family k n m f)
include h

theorem detect [IsAlgClosed M] (hd : ∀ w, (critical n f).IsRoot w → eval w (diff D f) = 0) :
    D = 0 := by
  have hn : critical n f ≠ 0 :=
    ne_zero_of_natDegree_gt (by rw [h.critical_degree];exact h.pos)
  have he : critical n f ∣ diff D f := simple_divides hn (fun _ hw => h.simple_critical hw) hd
  apply h.trivial
  by_contra hz
  have ht := h.diff_bound D
  have hl := h.diff_zero D
  obtain ⟨q,hq⟩ := he
  rw [hq] at hz ht hl
  have hq' := right_ne_zero_of_mul hz
  rw [natDegree_mul hn hq',h.critical_degree] at ht
  have hh : q.natDegree = 0 := by omega
  rw [eval_mul] at hl
  apply hq'
  rw [eq_C_of_natDegree_eq_zero hh,coeff_zero_eq_eval_zero,
    (mul_eq_zero.mp hl).resolve_left h.critical_zero,map_zero]

theorem detect_joint [IsAlgClosed M] {Ω : Type} [Field Ω] [Algebra M Ω] {z : Ω}
    (ht : Transcendental M z) {b : Ω}
    (hb : Presented (flow D n f) (critical n f) z b)
    (hg : z ∈ M⟮aeval z f / z^n,b⟯) : D = 0 := by
  have hz : z ≠ 0 := fun he => ht (he.symm ▸ isAlgebraic_zero)
  have hs : ∀ a ∈ ({aeval z f / z^n,b} : Set Ω), Presented (flow D n f) (critical n f) z a := by
    rintro a (rfl|ha)
    · exact first_invariant hz _ _ _
    exact (Set.mem_singleton_iff.mp ha).symm ▸ hb
  apply h.detect
  intro w hw
  have he := critical_fixed (flow_leibniz D n f) (flow_constants D n f)
    ht hs hg (h.simple_critical hw)
  rw [flow_X,eval_neg,neg_eq_zero,eval_mul,eval_X] at he
  exact (mul_eq_zero.mp he).resolve_left (fun e => h.critical_zero (e ▸
    (show eval w (critical n f) = 0 from hw)))

end Family

end Septic.Motions

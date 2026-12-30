import Septic.MotionsProjective
import Septic.MotionsCritical

/-! Записка 61. §8. Конечность множества всех аффинных точек над критическими значениями, включая значение 1. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}
variable {a b c e : M} {i j l : Fin n}
variable {Ω : Type} [Field Ω] [Algebra M Ω]

def fibers (n : ℕ) (f : M[X]) : Set M :=
  {u | ∃ w, (critical n f).IsRoot w ∧ eval u f = target n f w * u^n}

theorem Family.finite_fibers [CharZero M] (h : Family k n m f) : (fibers n f).Finite := by
  have hn := h.pos.trans h.lt
  have hr : critical n f ≠ 0 := ne_zero_of_natDegree_gt
    (show 0 < (critical n f).natDegree by rw [h.critical_degree];exact h.pos)
  let A (w : M) := f - C (target n f w) * X^n
  have ha (w : M) : A w ≠ 0 := by
    intro he
    have hh := congrArg (eval 0) he
    unfold A at hh
    rw [eval_sub,eval_mul,eval_pow,eval_X,zero_pow hn.ne',mul_zero,sub_zero,
      eval_zero,← coeff_zero_eq_eval_zero,h.base] at hh
    exact one_ne_zero hh
  have he := (finite_setOf_isRoot hr).biUnion (t:=fun w => {u | (A w).IsRoot u})
    (fun w _ => finite_setOf_isRoot (ha w))
  apply he.subset
  rintro u ⟨w,hw,hu⟩
  refine Set.mem_iUnion₂.mpr ⟨w,hw,?_⟩
  change eval u (f - C (target n f w) * X^n) = 0
  rw [eval_sub,eval_mul,eval_C,eval_pow,eval_X,hu,sub_self]

theorem Family.finite_union [Algebra.IsAlgebraic M Ω]
    [Algebra k Ω] [IsScalarTower k M Ω] [CharZero Ω]
    (h : Family k n m f) (x : Fin n → M) :
    (Set.range (algebraMap M Ω ∘ x) ∪ fibers n (f.map (algebraMap M Ω))).Finite :=
  (Set.finite_range _).union (h.lift (A:=Ω)).finite_fibers

end Septic.Motions

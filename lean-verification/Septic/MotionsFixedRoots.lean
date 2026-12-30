import Septic.MotionsCriticalDelta
import Septic.Constants

/-! Записка 61. §5. Алгебраичность над полем констант и неподвижность критических значений по дискриминанту. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}

theorem algebraic_of_diff (hp : P ≠ 0) (hd : diff D P = 0) {w : M} (hw : P.IsRoot w) :
    IsAlgebraic (constants D) w := by
  have hh (i : ℕ) : P.coeff i ∈ constants D := by
    rw [mem_constants,← coeff_diff,hd,coeff_zero]
  have hl : P ∈ lifts (algebraMap (constants D) M) :=
    (lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_,hh i⟩,rfl⟩
  obtain ⟨q,hq⟩ := hl
  change q.map (algebraMap (constants D) M) = P at hq
  refine ⟨q,fun he => hp (by rw [← hq,he,Polynomial.map_zero]),?_⟩
  rw [← eval_map_algebraMap,hq]
  exact hw

theorem fixed_of_diff [CharZero M] (hp : P ≠ 0) (hd : diff D P = 0)
    {w : M} (hw : P.IsRoot w) : D w = 0 :=
  zero_on_algebraic (overConstants D (constants D) (fun _ ha => ha)) (algebraic_of_diff hp hd hw)

namespace Family
variable [CharZero M] [IsAlgClosed M] (h : Family k n m f)
include h

theorem fixed_target (hp : 0 < P.natDegree) (hd : diff D (branchDelta n f P) = 0)
    {w : M} (hw : (critical n f).IsRoot w) :
    IsAlgebraic (constants D) (target n f w) := by
  by_cases ht : target n f w = 1
  · rw [ht];exact isAlgebraic_one
  have ha := algebraic_of_diff (h.delta_nonzero hp) hd (h.critical_delta hw ht P)
  simpa only [inv_inv,sub_sub_cancel] using
    (isAlgebraic_one (R:=constants D) (A:=M)).sub ha.inv

theorem detect_delta (hp : 0 < P.natDegree) (hd : diff D (branchDelta n f P) = 0) : D = 0 := by
  apply h.detect_speed
  intro w hw
  exact zero_on_algebraic (overConstants D (constants D) (fun _ ha => ha))
    (h.fixed_target hp hd hw)

end Family

end Septic.Motions

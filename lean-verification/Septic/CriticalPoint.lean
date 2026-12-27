import Septic.CriticalNormal
import Septic.FractionValues

/-! Записка 45. Одной конечной рациональной критической точки
достаточно для нормировки над исходным полем. -/
namespace Septic
open Polynomial IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {E : IntermediateField k Ω} {P Q : E[X]} {r : E} {t z : Label → Ω}

theorem quadratic_inversion {F : Type} [Field F] [Algebra F Ω] (x : Ω) (r : F)
    (hx : x - algebraMap F Ω r ≠ 0) {P : F[X]} (hp : P.natDegree ≤ 2) :
    let y := (x - algebraMap F Ω r)⁻¹
    aeval x P * y^2 = algebraMap F Ω (P.eval r) * y^2 +
      algebraMap F Ω ((derivative P).eval r) * y + algebraMap F Ω (P.coeff 2) := by
  intro y
  have he : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X^2 := by
    simpa [Finset.sum_range_succ] using P.as_sum_range_C_mul_X_pow' (show P.natDegree < 3 by omega)
  let a := P.coeff 0
  let b := P.coeff 1
  let c := P.coeff 2
  change aeval x P * y^2 = _ + algebraMap F Ω c
  change P = C a + C b * X + C c * X^2 at he
  rw [he]
  simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,derivative_C_mul,derivative_X_pow,
    derivative_C,derivative_X,eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_zero,eval_one,
    map_natCast,map_one,map_zero,eval_natCast,show 2-1 = (1:ℕ) from rfl]
  unfold y
  field_simp
  ring

theorem FractionValues.rational_critical [CharZero Ω] (h : FractionValues P Q t z)
    (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2)
    (ht : t 0 ∉ E) (hz : z 0 ∉ E)
    (hw : (derivative P * Q - P * derivative Q).eval r = 0) :
    OneSquare E (t 0) (z 0) := by
  let y := (t 0 - algebraMap E Ω r)⁻¹
  have hn : t 0 - algebraMap E Ω r ≠ 0 := sub_ne_zero.mpr
    (fun he => ht (he.symm ▸ (show algebraMap E Ω r ∈ E from r.property)))
  have hh : Mobius E (t 0) y := by
    have hu := (Mobius.shift (E.neg_mem r.property) (t 0))
    rw [← sub_eq_add_neg] at hu
    exact hu.trans (Mobius.reciprocal E hn)
  apply OneSquare.left hh
  have hq' := quadratic_inversion (t 0) r hn hq
  have hp' := quadratic_inversion (t 0) r hn hp
  have hy : aeval (t 0) Q * y^2 ≠ 0 := mul_ne_zero (h.1 0) (pow_ne_zero _ (inv_ne_zero hn))
  apply critical_normal (P.eval r).property ((derivative P).eval r).property (P.coeff 2).property
    (Q.eval r).property ((derivative Q).eval r).property (Q.coeff 2).property hz
  · exact hq' ▸ hy
  · exact (eq_div_iff (show aeval (t 0) Q * y^2 ≠ 0 from hy) |>.mpr
      (by rw [← mul_assoc,mul_comm (z 0),h.2]) |>.trans
      (congrArg₂ (· / ·) hp' hq'))
  · rw [eval_sub,eval_mul,eval_mul,sub_eq_zero] at hw
    exact congrArg E.val hw.symm

end Septic

import Septic.QuarticMotionPlane

/-! Записка 62. §2. Восстановление T по классу обратного к zB′ по модулю R. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

variable [CharZero M] {t : M}

theorem unique_representative (hf : Family k 7 3 f) (hP : P.natDegree ≤ 3) (hQ : Q.natDegree ≤ 3)
    (hp : eval 0 P = 0) (hq : eval 0 Q = 0) (h : critical 7 f ∣ P - Q) : P = Q := by
  obtain ⟨c,hc⟩ := scalar_critical hf ((natDegree_sub_le ..).trans (max_le hP hQ)) h
  have hh := congrArg (eval 0) hc
  rw [eval_sub,hp,hq,sub_zero,eval_mul,eval_C] at hh
  have hz := (mul_eq_zero.mp hh.symm).resolve_right hf.critical_zero
  rw [hz,map_zero,zero_mul] at hc
  exact sub_eq_zero.mp hc

theorem solve_modular (hf : Family k 7 3 f) (ht : t ≠ 0) (he : flow D 7 f B = C t * f) :
    IsCoprime (critical 7 f) (X * derivative B) ∧
    ∀ T : M[X], T.natDegree ≤ 3 → eval 0 T = 0 →
      (critical 7 f ∣ X * T * derivative B + C t * f ↔ T = diff D f) := by
  have hh := coprime hf ht he
  have hc : IsCoprime (critical 7 f) (X * derivative B) :=
    hh.of_mul_right_left.of_mul_right_left.mul_right hh.of_mul_right_right
  refine ⟨hc,fun T hd hz => ?_⟩
  have hD : critical 7 f ∣ X * diff D f * derivative B + C t * f := by
    refine ⟨diff D B,?_⟩
    rw [flow_apply] at he
    linear_combination -he
  constructor
  · intro hm
    apply unique_representative hf hd (hf.diff_bound D) hz (hf.diff_zero D)
    apply hc.dvd_of_dvd_mul_left
    convert dvd_sub hm hD using 1
    ring
  rintro rfl
  exact hD

end Septic.QuarticMotion

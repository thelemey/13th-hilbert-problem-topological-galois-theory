import Septic.QuarticRepresentative
import Septic.MotionsLift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Записка 62, §2. Наличие обратного класса и проверка
восстановления непосредственно из тождества (2). -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {f U P T B : M[X]} {t b : M}

theorem inverse_of_congruence (hf : Family k 7 3 f) (ht : t ≠ 0)
    (hr : critical 7 f ∣ X * T * derivative P + C t * f) :
    ∃ U : M[X], U.natDegree ≤ 3 ∧ eval 0 U = 0 ∧
      critical 7 f ∣ X * U * derivative P - 1 := by
  let Ω := AlgebraicClosure M
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap M Ω).injective
  have hc : IsCoprime (critical 7 f) f := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed M Ω _ _).mpr
    intro z
    by_cases hz : aeval z (critical 7 f) = 0
    · right
      have hw : (critical 7 (f.map (algebraMap M Ω))).IsRoot z := by
        rw [lift_critical,IsRoot.def,eval_map]
        exact hz
      have h := (hf.lift (A:=Ω)).critical_not_root hw
      rw [eval_map] at h
      exact h
    exact Or.inl hz
  obtain ⟨A,B,h⟩ := hc
  obtain ⟨Q,hQ⟩ := hr
  let V := -C t⁻¹ * B * T
  have hv : critical 7 f ∣ X * V * derivative P - 1 := by
    refine ⟨-C t⁻¹ * B * Q - A,?_⟩
    have hi : C t * C t⁻¹ = (1 : M[X]) := by rw [← map_mul,mul_inv_cancel₀ ht,map_one]
    unfold V
    linear_combination -C t⁻¹ * B * hQ + h + B * f * hi
  obtain ⟨hd,hz,Q',hq⟩ := liftZero_spec hf.critical_degree hf.critical_zero V
  refine ⟨_,hd,hz,?_⟩
  obtain ⟨W,hw⟩ := hv
  refine ⟨W - X * Q' * derivative P,?_⟩
  linear_combination hw - X * derivative P * hq

theorem reconstruction_from_flow {D : Derivation k M M}
    (hf : Family k 7 3 f) (ht : t ≠ 0) (he : flow D 7 f B = C t * f)
    (hb : b ≠ 0) (hp : derivative P = C b * derivative B) :
    ∃ U : M[X], U.natDegree ≤ 3 ∧ eval 0 U = 0 ∧
      critical 7 f ∣ X * U * derivative P - 1 ∧
      diff D f = liftZero (critical 7 f) (-(C (b*t) * f * U)) ∧
      ∀ s : M, diff D f ≠ C s * U := by
  have hr : critical 7 f ∣ X * diff D f * derivative P + C (b*t) * f := by
    refine ⟨C b * diff D B,?_⟩
    rw [hp,map_mul]
    rw [flow_apply] at he
    linear_combination -C b * he
  obtain ⟨U,hd,hz,hi⟩ := inverse_of_congruence hf (mul_ne_zero hb ht) hr
  refine ⟨U,hd,hz,hi,normalized_flow hf he hp hi,fun s hs => ?_⟩
  exact bare_inverse_impossible hf (mul_ne_zero hb ht) hr hi s (by rw [hs,sub_self];exact dvd_zero _)

end Septic.QuarticMotion

import Septic.QuarticResidual

/-! Записка 62, §2, после (3). Выбор представителя
с нулевым свободным членом и явное восстановление T. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M]
    {f R U P T : M[X]} {t : M}

noncomputable def liftZero (R V : M[X]) : M[X] :=
  V % R - C (eval 0 (V % R) / eval 0 R) * R

theorem liftZero_spec (hr : R.natDegree = 3) (hz : eval 0 R ≠ 0) (V : M[X]) :
    (liftZero R V).natDegree ≤ 3 ∧ eval 0 (liftZero R V) = 0 ∧ R ∣ V - liftZero R V := by
  unfold liftZero
  refine ⟨(natDegree_sub_le ..).trans (max_le ?_ ?_),?_,?_⟩
  · have hh := natDegree_mod_lt V (show R.natDegree ≠ 0 by omega)
    omega
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add,hr]
  · rw [eval_sub,eval_mul,eval_C,div_mul_cancel₀ _ hz,sub_self]
  refine ⟨V / R + C (eval 0 (V % R) / eval 0 R),?_⟩
  linear_combination -(EuclideanDomain.div_add_mod V R)

theorem liftZero_eq (hr : R.natDegree = 3) (hz : eval 0 R ≠ 0)
    (ht : T.natDegree ≤ 3) (ht₀ : eval 0 T = 0) (V : M[X]) :
    R ∣ T - V ↔ T = liftZero R V := by
  obtain ⟨hd,he,hv⟩ := liftZero_spec hr hz V
  constructor
  · intro h
    have hu : R ∣ T - liftZero R V := by simpa using dvd_add h hv
    by_contra hn
    have hp := sub_ne_zero.mpr hn
    have hl := (natDegree_sub_le T (liftZero R V)).trans (max_le ht hd)
    obtain ⟨q,hq⟩ := hu
    rw [hq] at hl hp
    rw [natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),hr] at hl
    have h₀ := congrArg (eval 0) hq
    rw [eval_sub,ht₀,he,sub_zero,eval_mul] at h₀
    have hq₀ := (mul_eq_zero.mp h₀.symm).resolve_left hz
    rw [← coeff_zero_eq_eval_zero] at hq₀
    exact (right_ne_zero_of_mul hp)
      ((eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)).trans
        (by rw [hq₀,map_zero]))
  rintro rfl
  simpa only [neg_sub] using dvd_neg.mpr hv

theorem liftZero_C_mul (hr : R.natDegree = 3) (hz : eval 0 R ≠ 0) (s : M) (V : M[X]) :
    liftZero R (C s * V) = C s * liftZero R V := by
  obtain ⟨hd,he,hv⟩ := liftZero_spec hr hz V
  have hd' : (C s * liftZero R V).natDegree ≤ 3 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    exact hd
  have he' : eval 0 (C s * liftZero R V) = 0 := by rw [eval_mul,he,mul_zero]
  symm
  apply (liftZero_eq hr hz hd' he' _).mp
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (by simpa only [neg_sub] using dvd_neg.mpr hv) _

variable [CharZero M]

theorem reconstruct (hf : Family k 7 3 f)
    (ht : T.natDegree ≤ 3) (ht₀ : eval 0 T = 0)
    (hi : critical 7 f ∣ X * U * derivative P - 1) :
    critical 7 f ∣ X * T * derivative P + C t * f ↔
      T = liftZero (critical 7 f) (-(C t * f * U)) := by
  rw [← liftZero_eq hf.critical_degree hf.critical_zero ht ht₀]
  obtain ⟨A,hA⟩ := hi
  constructor
  · rintro ⟨Q,hQ⟩
    refine ⟨U * Q - T * A,?_⟩
    linear_combination U * hQ - T * hA
  rintro ⟨Q,hQ⟩
  refine ⟨X * derivative P * Q - C t * f * A,?_⟩
  linear_combination X * derivative P * hQ - C t * f * hA

theorem normalized_flow {D : Derivation k M M} {B : M[X]} {b : M}
    (hf : Family k 7 3 f) (he : flow D 7 f B = C t * f)
    (hb : derivative P = C b * derivative B)
    (hi : critical 7 f ∣ X * U * derivative P - 1) :
    diff D f = liftZero (critical 7 f) (-(C (b*t) * f * U)) := by
  apply (reconstruct hf (hf.diff_bound D) (hf.diff_zero D) hi).mp
  refine ⟨C b * diff D B,?_⟩
  rw [hb,map_mul]
  rw [flow_apply] at he
  linear_combination -C b * he

theorem projected_flow {D : Derivation k M M} {B : M[X]} {b : M}
    (hf : Family k 7 3 f) (he : flow D 7 f B = C t * f)
    (hb : derivative P = C b * derivative B)
    (hi : critical 7 f ∣ X * U * derivative P - 1) :
    diff D f = C (-(b*t)) * liftZero (critical 7 f) (f * U) := by
  rw [normalized_flow hf he hb hi]
  simpa only [map_neg,neg_mul,mul_assoc] using
    liftZero_C_mul hf.critical_degree hf.critical_zero (-(b*t)) (f*U)

end Septic.QuarticMotion

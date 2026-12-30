import Septic.QuarticMotionFlow

/-! Записка 62. §2. Скорость в критической точке и взаимная простота знаменателей над исходным полем. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

variable [CharZero M] {t : M}

theorem critical_speed (hf : Family k 7 3 f) (ht : t ≠ 0)
    (he : flow D 7 f B = C t * f) (hw : (critical 7 f).IsRoot w) :
    eval w (derivative B) ≠ 0 ∧ eval w (diff D f) ≠ 0 ∧
    eval w (diff D f) = -(t * eval w f) / (w * eval w (derivative B)) := by
  have hh := congrArg (eval w) he
  rw [flow_apply,eval_sub,eval_mul,show eval w (critical 7 f) = 0 from hw,zero_mul,
    zero_sub,eval_mul,eval_mul,eval_X,eval_mul,eval_C] at hh
  have hu : w * eval w (diff D f) * eval w (derivative B) ≠ 0 := by
    intro hz
    rw [hz,neg_zero] at hh
    exact (mul_ne_zero ht (hf.critical_not_root hw)) hh.symm
  have hb := right_ne_zero_of_mul hu
  refine ⟨hb,right_ne_zero_of_mul (left_ne_zero_of_mul hu),?_⟩
  apply (eq_div_iff (mul_ne_zero (hf.critical_ne hw) hb)).mpr
  linear_combination -hh

theorem coprime (hf : Family k 7 3 f) (ht : t ≠ 0)
    (he : flow D 7 f B = C t * f) :
    IsCoprime (critical 7 f) (X * diff D f * derivative B) := by
  let Ω := AlgebraicClosure M
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap M Ω).injective
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed M Ω _ _).mpr
  intro z
  by_cases hz : aeval z (critical 7 f) = 0
  · right
    have hw : (critical 7 (f.map (algebraMap M Ω))).IsRoot z := by
      rw [lift_critical,IsRoot.def,eval_map]
      exact hz
    have hn : aeval z f ≠ 0 := by
      have hh := (hf.lift (A:=Ω)).critical_not_root hw
      rw [eval_map] at hh
      exact hh
    have hh := congrArg (aeval z) he
    rw [flow_apply,map_sub,map_mul,hz,zero_mul,zero_sub,map_mul (aeval z) (C t) f,aeval_C] at hh
    intro hu
    rw [hu,neg_zero] at hh
    exact (mul_ne_zero (show algebraMap M Ω t ≠ 0 from fun e => ht ((algebraMap M Ω).injective (e.trans (map_zero _).symm))) hn)
      hh.symm
  exact Or.inl hz

end Septic.QuarticMotion

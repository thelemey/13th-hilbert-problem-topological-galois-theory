import Septic.MotionsLiftMotion
import Septic.MotionsGenericFiber

/-! Записка 61. §8. Неподвижность каждого значения P/Q на общем слое при тождественно нулевой линеаризации. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}
variable [Algebra k Ω] {δ : Derivation k Ω Ω}

theorem Family.flow_value (h : Family k n m f) (he : ExtendsDerivation D δ)
    (hz : Transcendental M z) (ht : δ (aeval z f / z^n) = 0) (P : M[X]) :
    aeval z (critical n f) * δ (aeval z P) = aeval z (flow D n f P) := by
  have hn : z ≠ 0 := fun e => hz (e.symm ▸ isAlgebraic_zero)
  have hv := velocity_relation (f:=f) (D:=D) (δ:=δ) he
    (div_mul_cancel₀ _ (pow_ne_zero n hn)).symm ht (h.pos.trans h.lt)
  rw [diff_aeval (D:=D) (δ:=δ) he,flow_apply,map_sub,map_mul,map_mul,map_mul,aeval_X]
  linear_combination aeval z (derivative P) * hv

theorem Family.fixed_ratio [CharZero M] (h : Family k n m f)
    (he : ExtendsDerivation D δ) (hz : Transcendental M z)
    (ht : δ (aeval z f / z^n) = 0) (ho : flow D n f P * Q = P * flow D n f Q) :
    δ (aeval z P / aeval z Q) = 0 := by
  have hc : aeval z (critical n f) ≠ 0 := fun e => h.critical_zero (by
    rw [transcendental_iff_injective.mp hz (e.trans (map_zero _).symm),eval_zero])
  have hg := congrArg (aeval z) ho
  rw [map_mul,map_mul,← h.flow_value he hz ht,← h.flow_value he hz ht] at hg
  rw [δ.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  apply mul_eq_zero_of_right
  apply mul_left_cancel₀ hc
  rw [mul_zero]
  linear_combination hg

end Septic.Motions

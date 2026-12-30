import Septic.MotionsLift

/-! Записка 61. §§3,5. Действие продолженного дифференцирования на переменную z и на B(z). -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}
variable [Algebra k Ω] {δ : Derivation k Ω Ω}

theorem diff_aeval (he : ∀ a : M, δ (algebraMap M Ω a) = algebraMap M Ω (D a))
    (z : Ω) (P : M[X]) : δ (aeval z P) = aeval z (diff D P) + aeval z (derivative P) * δ z := by
  rw [← eval_map_algebraMap,diff_eval,lift_coefficients he,derivative_map,
    eval_map_algebraMap,eval_map_algebraMap]

theorem velocity_relation (he : ∀ a : M, δ (algebraMap M Ω a) = algebraMap M Ω (D a))
    (hf : aeval z f = t*z^n) (ht : δ t = 0) (hn : 0 < n) :
    aeval z (critical n f) * δ z = -(z * aeval z (diff D f)) := by
  have hh := congrArg δ hf
  rw [diff_aeval he,δ.leibniz,ht,smul_zero,add_zero,δ.leibniz_pow,
    nsmul_eq_mul,smul_eq_mul,smul_eq_mul] at hh
  have hz : z^n = z^(n-1)*z := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [critical,map_sub,map_mul,map_mul,aeval_X,aeval_C,map_natCast,hf,hz]
  linear_combination z*hh

theorem Family.fixed_image [CharZero M] (h : Family k n m f)
    (he : ∀ a : M, δ (algebraMap M Ω a) = algebraMap M Ω (D a)) (hz : Transcendental M z)
    (ht : δ (aeval z f / z^n) = 0) (hp : flow D n f P = 0) : δ (aeval z P) = 0 := by
  have hn : z ≠ 0 := fun e => hz (e.symm ▸ isAlgebraic_zero)
  have hc : aeval z (critical n f) ≠ 0 := fun e => h.critical_zero (by
    rw [transcendental_iff_injective.mp hz (e.trans (map_zero _).symm),eval_zero])
  have hv := velocity_relation (f:=f) he (div_mul_cancel₀ _ (pow_ne_zero n hn)).symm ht
    (h.pos.trans h.lt)
  have hd := congrArg (aeval z) hp
  rw [flow_apply,map_sub,map_mul,map_mul,map_mul,aeval_X,map_zero] at hd
  apply mul_left_cancel₀ hc
  rw [diff_aeval he,mul_zero]
  linear_combination hd + aeval z (derivative P) * hv

end Septic.Motions

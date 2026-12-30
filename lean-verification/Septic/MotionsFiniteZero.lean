import Septic.DiscriminantRational
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Записка 61. §8. Нули неподвижной дроби вне полюсов. Сокращение числителя и знаменателя учтено явно. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}
variable [Algebra k Ω] {δ : Derivation k Ω Ω}

theorem fixed_finite_zero [CharZero M] (h : ExtendsDerivation D δ)
    (ht : Transcendental M t) (hd : δ t = 0) (hb : δ b = 0) (hn : b ≠ 0)
    (hq : aeval t Q ≠ 0) (he : aeval t P = b * aeval t Q)
    {w : M} (hp : eval w P = 0) (hw : eval w Q ≠ 0) : D w = 0 := by
  let j := algebraMap M[X] (RatFunc M)
  let r := j P / j Q
  have hh : Q ≠ 0 := fun h => hq (by rw [h,map_zero])
  have hc : r.num * Q = P * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hh).mpr rfl
  have hu : aeval t r.num = b * aeval t r.denom := by
    apply mul_right_cancel₀ hq
    rw [← map_mul,hc,map_mul,he]
    ring
  have hz : aeval w r.num = 0 := by
    rw [coe_aeval_eq_eval]
    apply mul_right_cancel₀ hw
    rw [← eval_mul,hc,eval_mul,hp,zero_mul,zero_mul]
  have hs : ExtendsDerivation D D := fun _ => rfl
  exact stationary_zero h hd ht hb hn r.isCoprime_num_denom r.monic_denom hu hs hz

end Septic.Motions

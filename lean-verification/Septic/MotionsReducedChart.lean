import Septic.MotionsRationalDegree
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Записка 61. §4. Всякая трансцендентная функция от аргумента представляется несократимой непостоянной дробью. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}

theorem distinct_of_trans [Infinite M] (ht : Transcendental M (aeval z P / aeval z Q)) :
    Distinct P Q := by
  have hn : aeval z Q ≠ 0 := by
    intro he
    rw [he,div_zero] at ht
    exact ht isAlgebraic_zero
  have hv : ∃ v, eval v Q ≠ 0 := by
    by_contra! h
    have hh : Q = 0 := Polynomial.funext fun v => (h v).trans eval_zero.symm
    rw [hh,map_zero] at hn
    contradiction
  obtain ⟨v,hv⟩ := hv
  by_contra h
  have he : P * C (eval v Q) = C (eval v P) * Q := by
    apply Polynomial.funext
    intro w
    rw [eval_mul,eval_mul,eval_C,eval_C]
    exact not_ne_iff.mp fun hh => h ⟨w,v,hh⟩
  have hh : aeval z P / aeval z Q = algebraMap M Ω (eval v P / eval v Q) := by
    rw [map_div₀,div_eq_div_iff hn ((_root_.map_ne_zero _).mpr hv)]
    have hi := congrArg (aeval z) he
    rwa [map_mul,map_mul,aeval_C,aeval_C] at hi
  exact ht (hh.symm ▸ isAlgebraic_algebraMap _)

theorem reduced_chart [Infinite M] (hz : Transcendental M z) (ht : Transcendental M t)
    (hg : t ∈ M⟮z⟯) :
    ∃ P Q : M[X], IsCoprime P Q ∧ Distinct P Q ∧ t = aeval z P / aeval z Q := by
  obtain ⟨p,q,hpq⟩ := (mem_adjoin_simple_iff M t).mp hg
  have hq : aeval z q ≠ 0 := by
    intro he
    rw [he,div_zero] at hpq
    exact ht (hpq.symm ▸ isAlgebraic_zero)
  let r := algebraMap M[X] (RatFunc M) p / algebraMap M[X] (RatFunc M) q
  have hh : q ≠ 0 := fun h => hq (by rw [h,map_zero])
  have hc : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hh).mpr rfl
  have hd : aeval z r.denom ≠ 0 := fun e => r.monic_denom.ne_zero
    (transcendental_iff_injective.mp hz (e.trans (map_zero _).symm))
  have he : t = aeval z r.num / aeval z r.denom := by
    rw [hpq,div_eq_div_iff hq hd,← map_mul,← map_mul,hc]
  exact ⟨_,_,r.isCoprime_num_denom,distinct_of_trans (he ▸ ht),he⟩

end Septic.Motions

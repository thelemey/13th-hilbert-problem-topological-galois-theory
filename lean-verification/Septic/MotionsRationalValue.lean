import Septic.MotionsSmallRatio

/-! Записка 61. §4. Трансцендентность непостоянной дроби, алгебраичность аргумента и ненулевой вронскиан. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}

theorem Distinct.integral_of_value (h : Distinct P Q) (he : aeval z P = t * aeval z Q) :
    IsIntegral M⟮t⟯ z := by
  let c := AdjoinSimple.gen M t
  apply IsAlgebraic.isIntegral
  refine ⟨_,h.ne c,?_⟩
  rw [map_sub,map_mul,aeval_map_algebraMap,aeval_map_algebraMap,aeval_C,sub_eq_zero]
  exact he

theorem Distinct.transcendental (h : Distinct P Q) (hz : Transcendental M z) :
    Transcendental M (aeval z P / aeval z Q) := by
  intro ha
  let t := aeval z P / aeval z Q
  letI : Algebra.IsAlgebraic M M⟮t⟯ := isAlgebraic_adjoin_simple ha.isIntegral
  have he := h.integral_of_value (div_mul_cancel₀ _ (h.denom hz)).symm
  exact hz (he.trans_isAlgebraic M)

theorem trans_of_ratio (ht : Transcendental M (aeval z P / aeval z Q)) :
    Transcendental M z := by
  intro ha
  let K := M⟮z⟯
  letI : Algebra.IsAlgebraic M K := isAlgebraic_adjoin_simple ha.isIntegral
  let t : K := ⟨_,(mem_adjoin_simple_iff M _).mpr ⟨P,Q,rfl⟩⟩
  exact ht ((Algebra.IsAlgebraic.isAlgebraic (R:=M) t).algHom K.val)

theorem constant_of_divides [CharZero M] (h : P ∣ derivative P) : P.natDegree = 0 := by
  by_contra hn
  have hd : derivative P ≠ 0 := fun he => hn (natDegree_eq_zero_of_derivative_eq_zero he)
  have he := (natDegree_le_of_dvd h hd).trans (natDegree_derivative_le P)
  omega

theorem Distinct.wronskian [CharZero M] (hs : Distinct P Q) (hc : IsCoprime P Q) :
    derivative P * Q ≠ P * derivative Q := by
  intro h
  have hp := constant_of_divides (hc.dvd_of_dvd_mul_right (by rw [h];exact dvd_mul_right _ _))
  have hq := constant_of_divides (hc.symm.dvd_of_dvd_mul_left (by rw [← h];exact dvd_mul_left _ _))
  obtain ⟨v,w,hvw⟩ := hs
  rw [eq_C_of_natDegree_eq_zero hp,eq_C_of_natDegree_eq_zero hq,eval_C,eval_C,eval_C,
    eval_C] at hvw
  exact hvw rfl

end Septic.Motions

import Septic.MotionsFunctionDegree

/-! Записка 61. §8. Малая рациональная функция не может принадлежать полю первой функции. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}

def Distinct (P Q : M[X]) : Prop :=
  ∃ v w : M, eval v P * eval w Q ≠ eval w P * eval v Q

theorem Distinct.ne (h : Distinct P Q) {K : Type} [Field K] [Algebra M K] (c : K) :
    P.map (algebraMap M K) - C c * Q.map (algebraMap M K) ≠ 0 := by
  intro he
  have hh (v : M) : algebraMap M K (eval v P) = c * algebraMap M K (eval v Q) := by
    have hv := congrArg (eval (algebraMap M K v)) (sub_eq_zero.mp he)
    rwa [eval_map,eval₂_at_apply,eval_mul,eval_C,eval_map,eval₂_at_apply] at hv
  obtain ⟨v,w,hvw⟩ := h
  apply hvw
  apply (algebraMap M K).injective
  rw [map_mul,map_mul,hh,hh]
  ring

theorem Distinct.denom (h : Distinct P Q) (hz : Transcendental M z) :
    aeval z Q ≠ 0 := by
  intro he
  have hh : Q = 0 := (transcendental_iff_injective.mp hz) (he.trans (map_zero _).symm)
  obtain ⟨v,w,hvw⟩ := h
  simp [hh] at hvw

theorem small_ratio {K : IntermediateField M Ω} (hz : Transcendental M z)
    (h : Distinct P Q) (hp : P.natDegree < finrank K K⟮z⟯)
    (hq : Q.natDegree < finrank K K⟮z⟯) :
    aeval z P / aeval z Q ∉ K := by
  intro he
  let c : K := ⟨_,he⟩
  let g := P.map (algebraMap M K) - C c * Q.map (algebraMap M K)
  have hn : g ≠ 0 := h.ne c
  have hh : aeval z g = 0 := by
    unfold g
    rw [map_sub,map_mul,aeval_C,aeval_map_algebraMap,aeval_map_algebraMap,sub_eq_zero]
    exact (div_mul_cancel₀ _ (h.denom hz)).symm
  have hi : IsIntegral K z := IsAlgebraic.isIntegral ⟨g,hn,hh⟩
  have hl := natDegree_le_of_dvd (minpoly.dvd K z hh) hn
  rw [← IntermediateField.adjoin.finrank hi] at hl
  apply lt_irrefl (finrank K K⟮z⟯)
  refine lt_of_le_of_lt (hl.trans (natDegree_sub_le _ _)) (max_lt ?_ ?_)
  · rwa [natDegree_map]
  apply lt_of_le_of_lt natDegree_mul_le
  rwa [natDegree_C,zero_add,natDegree_map]

end Septic.Motions

import Septic.NinetyPole

/-! Записка 52. Степень подрасширения одного корня из порядков полюсов, без предположения о монодромии. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}

theorem in_field (l : k) (x : M) : f (algebraMap k M l) x ∈ k⟮x⟯ := by
  let D := k⟮x⟯
  have hh := mem_adjoin_simple_self k x
  exact D.mul_mem (D.mul_mem (D.toSubalgebra.pow_mem hh 4) (D.toSubalgebra.pow_mem (D.sub_mem hh D.one_mem) 2))
    (D.sub_mem hh (D.algebraMap_mem l))

theorem trans_of_value (hs : Transcendental k (f (algebraMap k M l) x)) :
    Transcendental k x := by
  intro ha
  haveI : Algebra.IsAlgebraic k k⟮x⟯ := isAlgebraic_adjoin_simple ha.isIntegral
  let z : k⟮x⟯ := ⟨_,in_field l x⟩
  exact hs ((Algebra.IsAlgebraic.isAlgebraic (R:=k) z).algHom k⟮x⟯.val)

variable [CharZero M] [IsAlgClosed k] (h : CurveField k M) (hs : Transcendental k s)
    (he : f (algebraMap k M l) x = s)
include h hs he

theorem degree_ratio : finrank k⟮s⟯ M = 7 * finrank k⟮x⟯ M := by
  have hx := trans_of_value (he.symm ▸ hs : Transcendental k (f (algebraMap k M l) x))
  obtain ⟨S,hS,hc⟩ := h.support {x,s}
  rw [← h.degree hS (hc s (by simp)) hs,← h.degree hS (hc x (by simp)) hx]
  unfold mapDegree
  rw [mul_sum]
  exact sum_congr rfl fun v hv => he ▸ pole_formula (hS v hv) l x

set_option maxHeartbeats 850000 in
theorem single_degree : finrank k⟮s⟯ k⟮s⟯⟮x⟯ = 7 := by
  have hx := trans_of_value (he.symm ▸ hs : Transcendental k (f (algebraMap k M l) x))
  haveI := finite_parameter h.fg h.trdeg hx
  have hl : k⟮s⟯ ≤ k⟮x⟯ := adjoin_simple_le_iff.mpr (he ▸ in_field l x)
  have he' : k⟮s⟯⟮x⟯.restrictScalars k = k⟮x⟯ := by
    rw [restrictScalars_adjoin_eq_sup,sup_eq_right.mpr hl]
  have hu : finrank k⟮s⟯⟮x⟯ M = finrank k⟮x⟯ M :=
    congrArg (fun D : IntermediateField k M => finrank D M) he'
  have hh := finrank_mul_finrank k⟮s⟯ k⟮s⟯⟮x⟯ M
  rw [hu,degree_ratio h hs he] at hh
  exact Nat.eq_of_mul_eq_mul_right (finrank_pos (R:=k⟮x⟯) (M:=M)) hh

end Septic.Ninety

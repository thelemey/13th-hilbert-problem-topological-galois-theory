import Septic.MotionsTangent

/-! Записка 61. §6. Нулевой полином вариации при P=X даёт тривиальное направление. -/
namespace Septic.Motions
open Polynomial Module
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n m d : ℕ}
    {x : Fin n → M} {f Q : M[X]} {D : Derivation k M M}

variable [CharZero M]

theorem Family.tangent_zero (h : Family k n m f)
    (he : critical n f * Q - X * diff D f = 0) : D = 0 ∧ Q = 0 := by
  have hn : critical n f ≠ 0 := fun h0 => h.critical_zero (by rw [h0,eval_zero])
  have he' := sub_eq_zero.mp he
  have h0 := congrArg (eval 0) he'
  rw [eval_mul,eval_mul,eval_X,zero_mul] at h0
  have hq : X ∣ Q := X_dvd_iff.mpr (by
    rw [coeff_zero_eq_eval_zero];exact (mul_eq_zero.mp h0).resolve_left h.critical_zero)
  obtain ⟨p,hp⟩ := hq
  rw [hp,mul_left_comm] at he'
  have hf : critical n f * p = diff D f := mul_left_cancel₀ X_ne_zero he'
  have hz : p = 0 := by
    by_contra ht
    have hu := h.diff_bound D
    rw [← hf,natDegree_mul hn ht,h.critical_degree] at hu
    have hv := h.diff_zero D
    rw [← hf,eval_mul] at hv
    apply ht
    rw [eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega),coeff_zero_eq_eval_zero,
      (mul_eq_zero.mp hv).resolve_left h.critical_zero,map_zero]
  exact ⟨h.trivial (by rw [← hf,hz,mul_zero]),by rw [hp,hz,mul_zero]⟩

theorem Family.tangent_injective (h : Family k n m f) (d : ℕ) :
    Function.Injective (tangentPoly k n d f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨hD,hQ⟩ := h.tangent_zero (D:=v.1) (Q:=v.2.val) hv
  exact Prod.ext hD (Subtype.ext hQ)

theorem Family.tangent_degree (h : Family k n m f) (hd : 0 < d) (v : Variations k M d) :
    (tangentPoly k n d f v).natDegree ≤ m+d := by
  have hv : v.2.val.natDegree ≤ d := by
    by_cases hz : v.2.val = 0
    · simp [hz]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp v.2.property))
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le_of_le h.critical_degree.le hv)
    ((natDegree_mul_le_of_le (natDegree_X (R:=M)).le (h.diff_bound v.1)).trans (by omega)))

end Septic.Motions

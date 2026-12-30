import Septic.QuarticMotionCritical

/-! Записка 62. §2. Первое ядро лежит в плоскости, порождённой B и первообразной R. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

variable [CharZero M] {t r : M}

theorem derivative_multiple (hf : Family k 7 3 f) (ht : t ≠ 0)
    (he : flow D 7 f B = C t * f)
    (hq : flow D 7 f Q - critical 7 f * A = C r * f) :
    critical 7 f ∣ derivative Q - C (r/t) * derivative B := by
  apply (coprime hf ht he).of_mul_right_left.dvd_of_dvd_mul_left
  refine ⟨diff D Q - A - C (r/t) * diff D B,?_⟩
  have hh : C (r/t) * C t = C r := by rw [← map_mul,div_mul_cancel₀ _ ht]
  rw [flow_apply] at he hq
  linear_combination C (r/t) * he - hq + f * hh

theorem scalar_critical (hf : Family k 7 3 f) (hd : P.natDegree ≤ 3)
    (h : critical 7 f ∣ P) : ∃ c : M, P = C c * critical 7 f := by
  by_cases hn : P = 0
  · exact ⟨0,by simp [hn]⟩
  obtain ⟨q,rfl⟩ := h
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hf.critical_degree] at hd
  have hq : q.natDegree = 0 := by omega
  exact ⟨q.coeff 0,by rw [← eq_C_of_natDegree_eq_zero hq,mul_comm]⟩

theorem plane (hf : Family k 7 3 f) (ht : t ≠ 0) (he : flow D 7 f B = C t * f)
    (hb : B.natDegree = 4) (hQ : Q.natDegree ≤ 4)
    (hq : flow D 7 f Q - critical 7 f * A = C r * f)
    {J : M[X]} (hj : derivative J = critical 7 f) :
    ∃ c d : M, Q = C (r/t) * B + C c * J + C d := by
  have hu := derivative_multiple hf ht he hq
  have hd : (derivative Q - C (r/t) * derivative B).natDegree ≤ 3 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_derivative_le Q).trans (by omega)
    exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le B).trans (by omega))
  obtain ⟨c,hc⟩ := scalar_critical hf hd hu
  let V := Q - C (r/t) * B - C c * J
  have hv : derivative V = 0 := by
    simp only [V,map_sub,derivative_C_mul,hj,hc,sub_self]
  exact ⟨c,V.coeff 0,by rw [← eq_C_of_derivative_eq_zero hv];unfold V;ring⟩

end Septic.QuarticMotion

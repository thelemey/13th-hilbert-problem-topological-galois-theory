import Septic.MotionsLinear
import Septic.MotionsInjective
import Septic.MotionsCritical
import Septic.MotionsHamilton

/-! Записка 62. §2. Производная значений четвёртой степени. Равенства (2) и (4). -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

theorem scalar_multiple {U : M[X]} (hf : Family k 7 3 f) (h : f ∣ U)
    (hu : U.natDegree ≤ 7) : ∃ t : M, U = C t * f := by
  by_cases hn : U = 0
  · exact ⟨0,by simp [hn]⟩
  obtain ⟨q,rfl⟩ := h
  have he := right_ne_zero_of_mul hn
  rw [natDegree_mul hf.monic.ne_zero he,hf.degree] at hu
  have hq : q.natDegree = 0 := by omega
  exact ⟨q.coeff 0,by rw [← eq_C_of_natDegree_eq_zero hq,mul_comm]⟩

variable [CharZero M] (hf : Family k 7 3 f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0)

include hf hi hx in
theorem lambda (hB : B.natDegree = 4) (hD : D ≠ 0)
    (h : ∀ i, D (values x B i) = 0) :
    ∃ t : M, t ≠ 0 ∧ flow D 7 f B = C t * f := by
  have hu := hf.flow_bound D B
  rw [hB] at hu
  obtain ⟨t,ht⟩ := scalar_multiple hf (hf.divides hi hx h) hu
  refine ⟨t,?_,ht⟩
  intro hz
  rw [hz,map_zero,zero_mul] at ht
  exact hD (hf.kernel (by omega : 0 < B.natDegree) ht)

include hf hi hx in
theorem correction (hQ : Q.natDegree ≤ 4) (hA : A.natDegree ≤ 4)
    (h : ∀ i, D (values x Q i) = values x A i) :
    ∃ t : M, flow D 7 f Q - critical 7 f * A = C t * f := by
  apply scalar_multiple hf
  · apply hf.vanishing hi hx
    intro i
    rw [eval_sub,flow_value D 7 (hx i),eval_mul,critical,eval_sub,eval_mul,eval_mul,
      eval_X,hx,mul_zero,sub_zero,show D (eval (x i) Q) = eval (x i) A from h i,sub_self]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (hf.flow_bound D Q).trans (by omega)
  exact natDegree_mul_le_of_le hf.critical_degree.le hA

end Septic.QuarticMotion

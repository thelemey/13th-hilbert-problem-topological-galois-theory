import Septic.CostSectionMatrix

/-! Записка 60. §4. В точке сечения матрица разделённых разностей специализируется в обратимую матрицу. -/
namespace Septic.Cost
open Finset MvPolynomial
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}

theorem evaluated_secant (A : Fin n × Fin (m+1) → M) (t s : Fin (m+1) → M) (j : Fin m) :
    ((aeval t).mapMatrix (secantMatrix A t)).mulVec s j.succ =
      ((j.val:M)+1) * ∑ i, plane A s i * plane A t i ^ j.val := by
  let f := (aeval t : RootRing M (m+1) →ₐ[M] M).toRingHom
  have he (i) : aeval t (divided (linearRow A i) (C (plane A t i)) j.val) =
      ((j.val:M)+1) * plane A t i ^ j.val :=
    divided_value f (eval_row A t i) (by simp [f]) _
  change (∑ l, aeval t (secantMatrix A t j.succ l) * s l) = _
  simp only [secantMatrix,Matrix.of_apply,Fin.cases_succ,map_sum,map_mul,he,aeval_C,
    Algebra.algebraMap_self,RingHom.id_apply,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,plane]
  congr 1
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem section_det [CharZero M] {V : ValuationSubring M} [CharZero (Resid V)]
    {e : Fin m ⊕ Fin r ≃ Fin n} (hA : ∀ p, Reduces V (A p) (specialPlane (Resid V) e p))
    (hr : 0 < r) (ht : PlaneSol A t) : aeval t (secantMatrix A t).det ≠ 0 := by
  rw [AlgHom.map_det]
  intro hz
  obtain ⟨s,hs,hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply hs
  apply plane_tangent hA hr ht
  constructor
  · have h₀ := congrFun hh 0
    change (∑ l, aeval t (secantMatrix A t 0 l) * s l) = 0 at h₀
    simpa [secantMatrix,apply_ite (aeval t),ite_mul] using h₀
  intro j
  have hj := congrFun hh j.succ
  rw [evaluated_secant,Pi.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_left (by exact_mod_cast Nat.succ_ne_zero j.val)

end Septic.Cost

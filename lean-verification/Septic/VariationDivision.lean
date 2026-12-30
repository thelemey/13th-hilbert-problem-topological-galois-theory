import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Записка 61, §6. Полиномиальная часть дифференциала при P=X.
Записываем вариацию разреженной семьи как δf=XU. -/
namespace Septic.Variation
open Polynomial
variable {M : Type} [Field M] {m d : ℕ} {R Q U Y : M[X]}

theorem coprime (h : R.eval 0 ≠ 0) : IsCoprime (X^2) R := by
  apply IsCoprime.pow_left
  exact (irreducible_X : Irreducible (X : M[X])).coprime_iff_not_dvd.mpr (by
    rwa [X_dvd_iff,coeff_zero_eq_eval_zero])

theorem kernel (hr : R.eval 0 ≠ 0) (hm : R.natDegree = m) (hu : U.natDegree < m)
    (he : R*Q-X^2*U = 0) : Q = 0 ∧ U = 0 := by
  have hn : R ≠ 0 := by rintro rfl; simp at hr
  have hd : R ∣ X^2*U := ⟨Q,(sub_eq_zero.mp he).symm⟩
  have hz : U = 0 := by
    by_contra h
    exact (hu.trans_le hm.ge).not_ge (natDegree_le_of_dvd
      ((coprime hr).symm.dvd_of_dvd_mul_left hd) h)
  rw [hz,mul_zero,sub_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_left hn,hz⟩

theorem solve (hr : R.eval 0 ≠ 0) (hm : R.natDegree = m) (hm' : 0 < m)
    (hd : 0 < d) (hy : Y.natDegree ≤ m+d) :
    ∃ Q U : M[X], Q.natDegree ≤ d ∧ U.natDegree < m ∧ R*Q-X^2*U = Y := by
  have hn : R ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨s,t,hs⟩ := coprime hr
  let U := (-s*Y)%R
  let Q := t*Y - X^2*((-s*Y)/R)
  have he : R*Q-X^2*U = Y := by
    have hu := EuclideanDomain.div_add_mod (-s*Y) R
    unfold Q U
    linear_combination Y * hs - X^2 * hu
  have hu : U.natDegree < m := by
    by_cases hz : U = 0
    · simpa [hz] using hm'
    apply (natDegree_lt_iff_degree_lt hz).mpr
    rw [← hm,← degree_eq_natDegree hn]
    exact EuclideanDomain.mod_lt _ hn
  refine ⟨Q,U,?_,hu,he⟩
  by_cases hq : Q = 0
  · simp [hq]
  have hb : (X^2*U).natDegree ≤ m+d := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  have hl := (natDegree_add_le Y (X^2*U)).trans (max_le hy hb)
  rw [← sub_eq_iff_eq_add.mp he,natDegree_mul hn hq,hm] at hl
  omega

end Septic.Variation

import Septic.HamiltonHessian

/-! Записка 46, лемма 3. Нормируем одну простую метку к единице.
При удвоенной метке a оставшиеся четыре значения определяются
с точностью до перестановки параметрами a и b. -/
namespace Septic
open Polynomial Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b : M} {i j l : Label} {A : Finset Label}

noncomputable def fourFactor {R : Type} [CommRing R] (a b : R) : R[X] :=
  X^4 + C (2*a+1)*X^3 + C (3*a^2+2*a+1)*X^2 + C (4*a^3+3*a^2+2*a+1)*X + C b

noncomputable def doubleFactor (a : M) : M[X] := (X-C a)^2*(X-1)

theorem double_expansion (a : M) :
    ∃ R : M[X], R.natDegree ≤ 3 ∧ doubleFactor a * fourFactor a 0 = X^7 + R := by
  refine ⟨C (-5*a^4 - 4*a^3 - 3*a^2 - 2*a - 1)*X^3 +
    C (4*a^5+8*a^4+6*a^3+4*a^2+2*a)*X^2 + C (-4*a^5-3*a^4-2*a^3-a^2)*X,
    by compute_degree!,?_⟩
  simp only [doubleFactor,fourFactor,map_add,map_sub,map_neg,map_mul,map_pow,map_one,
    map_zero,map_ofNat]
  ring

theorem hamilton_quartic [CharZero M] (h : Hamilton t) {Q : M[X]}
    (he : sevenPolynomial t = doubleFactor a * Q) : ∃ b, Q = fourFactor a b := by
  obtain ⟨R,hr,hr'⟩ := double_expansion a
  obtain ⟨P,hp,hp'⟩ := hamilton_tail h
  have hh : doubleFactor a * (Q - fourFactor a 0) = P-R := by
    rw [mul_sub,← he,hp',hr',add_sub_add_left_eq_sub]
  have hd : (doubleFactor a).natDegree = 3 := by unfold doubleFactor;compute_degree!
  have hb : (Q-fourFactor a 0).natDegree ≤ 0 := by
    by_cases hz : Q-fourFactor a 0 = 0
    · simp [hz]
    have hn : doubleFactor a ≠ 0 := by intro hf; simp [hf] at hd
    have hu := natDegree_sub_le P R
    rw [← hh,natDegree_mul hn hz,hd] at hu
    omega
  have hb' := eq_C_of_natDegree_le_zero hb
  refine ⟨(Q-fourFactor a 0).coeff 0,?_⟩
  refine (sub_eq_iff_eq_add.mp hb').trans ?_
  rw [add_comm]
  simp only [fourFactor,map_zero,add_zero]
end Septic

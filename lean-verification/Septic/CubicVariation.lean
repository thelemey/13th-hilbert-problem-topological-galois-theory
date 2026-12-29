import Septic.PoleComparison
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! Записка 49, §7. Короткая модель с параметром u.
Уравнение 2g v' - g' v = 2λg + b(3X+2) не имеет
полиномиального решения при ненулевом изменении параметра b. -/
namespace Septic.Deformation
open Polynomial
variable {F : Type} [Field F] [CharZero F] {u l b : F} {P : F[X]}

noncomputable def cubic (u : F) : F[X] := X^3 + C (3*u)*X + C (2*u)
noncomputable def variation (u l b : F) : F[X] :=
  C (2*l) * cubic u + C (3*b) * X + C (2*b)

omit [CharZero F] in
theorem cubic_derivative (u : F) : derivative (cubic u) = C 3*X^2 + C (3*u) := by
  norm_num [cubic,map_ofNat]

omit [CharZero F] in
theorem cubic_ne (u : F) : cubic u ≠ 0 := by
  intro h
  have he := congrArg (fun p : F[X] => p.coeff 3) h
  simp [cubic,coeff_X_pow] at he

theorem cubic_simple (h₀ : u ≠ 0) (h₁ : u+1 ≠ 0) (a : F) :
    (cubic u).rootMultiplicity a ≤ 1 := by
  by_contra! h
  obtain ⟨hp,hq⟩ := (one_lt_rootMultiplicity_iff_isRoot (cubic_ne u)).mp h
  rw [cubic_derivative] at hq
  simp [IsRoot,cubic] at hp hq
  have ha : a+1 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero (show (6:F) ≠ 0 by norm_num) h₀)
    linear_combination 3*hp-a*hq
  apply h₁
  apply (mul_eq_zero.mp _).resolve_left (show (3:F) ≠ 0 by norm_num)
  linear_combination hq - 3*(a-1)*ha

theorem small_degree (he : 2*cubic u * derivative P - derivative (cubic u)*P = variation u l b) :
    P.natDegree ≤ 1 := by
  by_contra! h
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ P.natDegree by omega)
  rw [Nat.add_comm] at hn
  have hd : (derivative P).natDegree ≤ n + 1 := (natDegree_derivative_le _).trans (by omega)
  have hc : (cubic u).natDegree ≤ 3 := by unfold cubic; compute_degree!
  have hg : (derivative (cubic u)).natDegree ≤ 2 := (natDegree_derivative_le _).trans (by omega)
  have hv : (variation u l b).natDegree ≤ 3 := by unfold variation cubic; compute_degree!
  have hz := coeff_eq_zero_of_natDegree_lt (show (variation u l b).natDegree < n+4 by omega)
  rw [← he,coeff_sub,mul_comm (2*cubic u),mul_comm (derivative (cubic u))] at hz
  have ha := coeff_mul_add_eq_of_natDegree_le hd (show (2*cubic u).natDegree ≤ 3 by
    unfold cubic; compute_degree!)
  have hb := coeff_mul_add_eq_of_natDegree_le hn.le hg
  rw [ha,hb,coeff_derivative,cubic_derivative] at hz
  have hp := leadingCoeff_ne_zero.mpr (show P ≠ 0 by intro h0; simp [h0] at h)
  rw [leadingCoeff,hn] at hp
  have hf : (↑(2*n+1) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_ne_zero hp hf
  norm_num [cubic,coeff_X_pow,two_mul] at hz
  push_cast
  linear_combination hz

end Septic.Deformation

import Septic.HasseCechQuotient
import Septic.HasseInfinityMinor

/-! Записка 55. §5. Формула (5) на одном мономе и исчезновение вкладов вне интервала когомологий. -/
namespace Septic.HasseWitt
open Finset Polynomial Pic Ninety IntermediateField
open scoped Classical WithZero IntermediateField LaurentPolynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {d : ℕ} (ht : Transcendental k t)

namespace Cech
open LaurentPolynomial
variable {four : Bool}

variable {D l : ℕ} {P : k[X]}

theorem shift_single (P : k[X]) (a : k) (m n : ℤ) :
    (toLaurent P * (LaurentPolynomial.C a * T m)^17 : k[T;T⁻¹]) n =
      toLaurent P (n - 17*m) * a^17 := by
  rw [mul_pow,T_pow,← map_pow,mul_comm (LaurentPolynomial.C _),← mul_assoc]
  have he (f : k[T;T⁻¹]) (b : k) : (f * LaurentPolynomial.C b : k[T;T⁻¹]) n = f n * b := by
    change (f * AddMonoidAlgebra.single (0:ℤ) b : k[T;T⁻¹]) n = _
    rw [AddMonoidAlgebra.mul_single_apply,neg_zero,add_zero]
  rw [he,shift_coeff,Nat.cast_ofNat]

theorem outside (hd : (P*X^d).natDegree ≤ 17 * D) (hl : l ∈ Ico 1 d) {m : ℤ}
    (hm : ¬ (-(D:ℤ) < m ∧ m < 0)) :
    toLaurent P (-(l:ℤ) - 17*m) = 0 := by
  rw [polynomial_coeff]
  have hh := mem_Ico.mp hl
  split
  · rename_i he
    let n := (-(l:ℤ) - 17*m).toNat
    have hu : (P*X^d).natDegree < n+d := by dsimp [n];omega
    have h := coeff_eq_zero_of_natDegree_lt hu
    rwa [coeff_mul_X_pow] at h
  rfl

theorem shift_sum (hd : (P*X^d).natDegree ≤ 17 * D) (hl : l ∈ Ico 1 d)
    (a : k) (m : ℤ) :
    (toLaurent P * (LaurentPolynomial.C a * T m)^17 : k[T;T⁻¹]) (-(l:ℤ)) =
    ∑ j : ↥(Ico 1 D), (if l ≤ 17*j.val then P.coeff (17*j.val-l) else 0) *
      (LaurentPolynomial.C a * T m : k[T;T⁻¹]) (-(j.val:ℤ)) ^ 17 := by
  rw [shift_single]
  by_cases hm : -(D:ℤ) < m ∧ m < 0
  · let r : ↥(Ico 1 D) := ⟨(-m).toNat,mem_Ico.mpr (by omega)⟩
    have hr : m = -(r.val:ℤ) := by dsimp [r];omega
    rw [sum_eq_single r]
    · rw [single_coeff,if_pos hr,show -(l:ℤ) - 17*m = -(l:ℤ) - -(↑(17*r.val):ℤ) by omega,
        ← shift_coeff,shifted_coeff]
    · intro j _ hj
      have hn : m ≠ -(j.val:ℤ) := fun h => hj (Subtype.ext (by omega))
      rw [single_coeff,if_neg hn,zero_pow (by decide : 17 ≠ 0),mul_zero]
    simp
  rw [outside hd hl hm,zero_mul]
  symm
  apply sum_eq_zero
  intro j _
  have hs := mem_Ico.mp j.property
  have hn : m ≠ -(j.val:ℤ) := by omega
  rw [single_coeff,if_neg hn,zero_pow (by decide : 17 ≠ 0),mul_zero]


end Cech

end Septic.HasseWitt

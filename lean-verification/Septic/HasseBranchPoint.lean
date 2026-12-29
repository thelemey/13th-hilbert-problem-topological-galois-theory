import Septic.HasseIrreducible
import Septic.FrobeniusCritical

/-! Записка 55. §2. Явное простое ветвление при t = −6. Тождество Безу отделяет единственный кратный корень. -/
namespace Septic.HasseWitt
open Finset Frobenius Polynomial
open scoped Classical
variable {k : Type} [Field k] [CharP k 17]

theorem unique_double {b : k} (hb : 1 < (family (-6 : k)).rootMultiplicity b) : b = -2 := by
  obtain ⟨hu,hv⟩ := (one_lt_rootMultiplicity_iff_isRoot
    (show family (-6:k) ≠ 0 from (monic_septic _ _ _).ne_zero)).mp hb
  simp only [IsRoot,← coe_aeval_eq_eval,family,eval_septic,eval_septic_derivative,f,fx] at hu hv
  linear_combination (-6*b^4+4*b^3+2*b+6)*hu +
    (-4*b^5-3*b^4+7*b^2+8*b+8)*hv +
    (2*b^11+b^10-3*b^8-10*b^7-10*b^6+27444*b^5-2736*b^4+16*b^3-24684*b^2-38417*b-21956)*
      seventeen_eq_zero k

theorem double_root (k : Type) [Field k] [CharP k 17] :
    (family (-6:k)).rootMultiplicity (-2) = 2 := by
  have hn : family (-6:k) ≠ 0 := (monic_septic _ _ _).ne_zero
  have hl : 1 < (family (-6:k)).rootMultiplicity (-2) := by
    rw [one_lt_rootMultiplicity_iff_isRoot hn]
    simp only [IsRoot,← coe_aeval_eq_eval,family,eval_septic,eval_septic_derivative,f,fx]
    exact ⟨by linear_combination -5495 * seventeen_eq_zero k,
      by linear_combination 2768 * seventeen_eq_zero k⟩
  apply le_antisymm _ hl
  by_contra! hh
  have he := isRoot_iterate_derivative_of_lt_rootMultiplicity hh
  have hz : (1284:k) ≠ 0 := by
    exact_mod_cast (show (↑(1284:ℕ) : k) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)
  apply hz
  change (derivative (derivative (family (-6:k)))).eval (-2) = 0 at he
  simp only [family,septic,derivative_add,derivative_mul,derivative_X_pow,
    derivative_X,derivative_C,derivative_one,zero_mul,add_zero,zero_add] at he
  norm_num at he
  exact he

omit [CharP k 17] in
noncomputable def vertical (b : k) : k[X] :=
  C (b^7) + X*C (b^3) + X*C (b^2) + X^6*C b + 1

theorem transverse (k : Type) [Field k] [CharP k 17] :
    (vertical (-2:k)).rootMultiplicity (-6) = 1 := by
  have hr : (vertical (-2:k)).IsRoot (-6) := by
    simp [IsRoot,vertical]
    linear_combination -5495 * seventeen_eq_zero k
  have hd : ¬ (derivative (vertical (-2:k))).IsRoot (-6) := by
    have hz : (93308:k) ≠ 0 := by
      exact_mod_cast (show (↑(93308:ℕ) : k) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)
    simp only [IsRoot,vertical,derivative_add,derivative_mul,derivative_X_pow,
      derivative_X,derivative_C,derivative_one]
    norm_num
    exact hz
  have hn : vertical (-2:k) ≠ 0 := by intro he; apply hd; simp [he]
  have hl := (rootMultiplicity_pos hn).mpr hr
  exact le_antisymm (le_of_not_gt fun h => hd ((one_lt_rootMultiplicity_iff_isRoot hn).mp h).2) hl

end Septic.HasseWitt

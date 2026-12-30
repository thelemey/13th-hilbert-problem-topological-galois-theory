import Septic.QuarticMotionSupport
import Septic.DifferentialBasis

/-! Записка 62. §3. Якобиан по трём степенным суммам и произведению на четырёх блоках. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}

theorem differentiate_product (D : Derivation k M M) (S : Finset Label)
    (hx : ∀ i, x i ≠ 0) :
    D (∏ i ∈ S, x i) = (∏ i ∈ S, x i) * ∑ i ∈ S, D (x i) / x i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,D.leibniz,ih,smul_eq_mul,smul_eq_mul]
    have he := mul_div_cancel₀ (D (x i)) (hx i)
    linear_combination -(∏ j ∈ S, x j) * he

theorem moment_diff (D : Derivation k M M) (hx : ∀ i, x i ≠ 0)
    (j : ℕ) (h : ∑ i, x i ^ j = 0) :
    (j : M) * (∑ i, D (x i) / x i * x i ^ j) = 0 := by
  cases j with
  | zero => simp
  | succ j =>
    have hh := congrArg D h
    rw [map_sum,map_zero] at hh
    rw [← hh,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [D.leibniz_pow,Nat.succ_sub_one,nsmul_eq_mul,smul_eq_mul,pow_succ]
    have he := div_mul_cancel₀ (D (x i)) (hx i)
    linear_combination ((j+1:ℕ):M) * x i ^ j * he

variable [CharZero M]

theorem stationary (D : Derivation k M M) (h : Hamilton x) (hp : ∏ i, x i = -1)
    (hc : (univ.image x).card ≤ 4) (i : Label) : D (x i) = 0 := by
  have hn : ∀ i, x i ≠ 0 := fun j => prod_ne_zero_iff.mp
    (show (∏ i, x i) ≠ 0 by rw [hp];simp) j (mem_univ _)
  have he : ∑ i, D (x i) / x i = 0 := by
    have hh := differentiate_product D univ hn
    rw [hp,map_neg,Derivation.map_one_eq_zero,neg_zero,neg_one_mul] at hh
    exact neg_eq_zero.mp hh.symm
  let p := fun z => D z / z
  suffices p (x i) = 0 from (div_eq_zero_iff.mp this).resolve_right (hn i)
  apply vanish_on (s:=univ.image x) (p:=p) (fun j _ => mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  intro j hj
  by_cases hz : j = 0
  · simpa only [p,hz,pow_zero,mul_one] using he
  have hh : ∑ i, x i ^ j = 0 := by
    have hu : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hu with rfl|rfl|rfl
    · simpa only [pow_one] using h.1
    · exact h.2.1
    exact h.2.2
  exact (mul_eq_zero.mp (moment_diff D hn j hh)).resolve_left (Nat.cast_ne_zero.mpr hz)

end Septic.QuarticMotion

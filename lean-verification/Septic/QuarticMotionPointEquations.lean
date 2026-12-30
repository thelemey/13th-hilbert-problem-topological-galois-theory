import Septic.QuarticMotionCotangent
import Septic.QuarticMotionBlockSums

/-! Записка 62. §8. Линеаризация уравнений корней в произвольной алгебре в рациональной точке. -/
namespace Septic.QuarticMotion
open scoped Classical
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {e : A →ₐ[K] K} {D : A →ₗ[K] K} {h : A}
open Finset
variable {X : Label → A}

theorem AtPoint.power (hd : AtPoint e D) (x : A) (n : ℕ) :
    D (x^n) = (n:K) * e x ^ (n-1) * D x := by
  induction n with
  | zero => simp [hd.one]
  | succ n ih =>
    rw [pow_succ,hd,ih,map_pow,Nat.cast_succ,Nat.succ_sub_one]
    cases n <;> simp only [Nat.succ_sub_one,Nat.cast_zero,pow_succ] <;> ring

theorem AtPoint.product (hd : AtPoint e D) (hx : ∀ i, e (X i) ≠ 0) (S : Finset Label) :
    D (∏ i ∈ S, X i) = e (∏ i ∈ S, X i) * ∑ i ∈ S, D (X i) / e (X i) := by
  induction S using Finset.induction_on with
  | empty => simp [hd.one]
  | insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,hd,ih,map_mul e]
    have he := mul_div_cancel₀ (D (X i)) (hx i)
    linear_combination -e (∏ j ∈ S, X j) * he

theorem AtPoint.moment (hd : AtPoint e D) (hx : ∀ i, e (X i) ≠ 0)
    (j : ℕ) (h : ∑ i, X i ^ j = 0) :
    (j : K) * (∑ i, D (X i) / e (X i) * e (X i) ^ j) = 0 := by
  cases j with
  | zero => simp
  | succ j =>
    have hh := congrArg D h
    rw [map_sum,map_zero] at hh
    rw [← hh,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hd.power,Nat.succ_sub_one,pow_succ]
    have he := div_mul_cancel₀ (D (X i)) (hx i)
    linear_combination ((j+1:ℕ):K) * e (X i) ^ j * he

theorem AtPoint.blocks [CharZero K] (hd : AtPoint e D)
    (hp : ∏ i, X i = -1) (hs : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∑ i, X i ^ j = 0)
    (hc : (univ.image (e ∘ X)).card = 4) : BlockSums (e ∘ X) (D ∘ X) := by
  have hn : ∀ i, e (X i) ≠ 0 := fun j => prod_ne_zero_iff.mp
    (show (∏ i, e (X i)) ≠ 0 by rw [← map_prod,hp];simp) j (mem_univ _)
  have he : ∑ i, D (X i) / e (X i) = 0 := by
    have hh := hd.product hn univ
    rw [hp,map_neg,hd.one,neg_zero,map_neg,map_one,neg_one_mul] at hh
    exact neg_eq_zero.mp hh.symm
  have ht : BlockSums (e ∘ X) (fun i => D (X i) / e (X i)) := by
    apply block_moments
    intro j hj
    by_cases hz : j = 0
    · simpa only [hz,pow_zero,mul_one] using he
    exact (mul_eq_zero.mp (hd.moment hn j (hs j (by omega) (by omega)))).resolve_left
      (Nat.cast_ne_zero.mpr hz)
  simpa only [Function.comp_def,id_eq,div_mul_cancel₀ _ (hn _)] using ht.multiply id

end Septic.QuarticMotion

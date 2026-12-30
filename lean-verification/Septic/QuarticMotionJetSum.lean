import Septic.QuarticMotionJet

/-! Записка 62. §5. Суммы и логарифмическая производная произведения первых приращений. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {ι : Type} {X : ι → M} {t : ι → k} {d : ι → Resid V}

namespace Jet

theorem sum (s : Finset ι) (h : ∀ i, Jet r c (X i) (t i) (d i)) :
    Jet r c (∑ i ∈ s, X i) (∑ i ∈ s, t i) (∑ i ∈ s, d i) := by
  refine ⟨by rw [map_sum];exact Reduces.sum s (fun i => (h i).value),?_⟩
  rw [map_sum,← sum_sub_distrib,mul_sum]
  exact Reduces.sum s (fun i => (h i).slope)

theorem product (s : Finset ι) (hr : OverBase V r) (h : ∀ i, Jet r c (X i) (t i) (d i))
    (hn : ∀ i, r (t i) ≠ 0) :
    Jet r c (∏ i ∈ s, X i) (∏ i ∈ s, t i)
      (r (∏ i ∈ s, t i) * ∑ i ∈ s, d i / r (t i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using fixed hr c 1
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have hh := (h i).mul ih hr
    rw [map_mul]
    convert hh using 1
    have he := mul_div_cancel₀ (d i) (hn i)
    linear_combination r (∏ j ∈ s, t j) * he

theorem zero_slope (hr : OverBase V r) (h : Jet r c 0 a u) : u = 0 :=
  (constant (b:=0) (by rw [map_zero];exact h) hr).2

theorem log_zero (hr : OverBase V r) [Fintype ι] (h : ∀ i, Jet r c (X i) (t i) (d i))
    (hn : ∀ i, r (t i) ≠ 0) (hp : ∏ i, X i = -1) :
    ∑ i, d i / r (t i) = 0 := by
  have hh := product univ hr h hn
  rw [hp,show (-1:M) = algebraMap k M (-1) by simp] at hh
  have he := (hh.constant hr).2
  rw [map_prod] at he
  exact (mul_eq_zero.mp he).resolve_left (prod_ne_zero_iff.mpr (fun i _ => hn i))

end Jet

end Septic.QuarticMotion

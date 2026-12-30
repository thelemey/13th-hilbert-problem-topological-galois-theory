import Septic.MotionsFormsBound

/-! Записка 61. §6. Индукция по степени для системы однородных образующих произвольных положительных степеней. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k I J : Type} [Field k] [Fintype I] [Fintype J]
    {H : J → MvPolynomial I k} {d : J → ℕ} {P : MvPolynomial I k}

variable {U : Submodule k (MvPolynomial I k)} {m : ℕ}

omit [Fintype I] in
theorem component_product {Q : MvPolynomial I k} {a : ℕ}
    (hq : Q.IsHomogeneous a) (ha : 0 < a) (hm : ∀ p ∈ U, p*Q ∈ U)
    (ih : ∀ r < m, ∀ P : MvPolynomial I k, P.IsHomogeneous r → P ∈ U)
    (P : MvPolynomial I k) : homogeneousComponent m (P*Q) ∈ U := by
  rw [← sum_homogeneousComponent P,sum_mul,map_sum]
  apply U.sum_mem
  intro r _
  have hp := homogeneousComponent_isHomogeneous r P
  rw [homogeneousComponent_of_mem (hp.mul hq)]
  split
  · exact hm _ (ih r (by omega) _ hp)
  exact U.zero_mem

theorem forms_induction {b : I → ℕ} (hb : ∀ i, X i ^ b i ∈ Ideal.span (Set.range H))
    (hd : ∀ j, 0 < d j) (hh : ∀ j, (H j).IsHomogeneous (d j))
    (hu : restrictTotalDegree I k (∑ i, b i) ≤ U)
    (hm : ∀ j, ∀ p ∈ U, p*H j ∈ U) (P : MvPolynomial I k) : P ∈ U := by
  have he (m : ℕ) (Q : MvPolynomial I k) (hq : Q.IsHomogeneous m) : Q ∈ U := by
    induction m using Nat.strong_induction_on generalizing Q with
    | h m ih =>
      by_cases hl : m ≤ ∑ i, b i
      · exact hu ((mem_restrictTotalDegree _ _ _).mpr (hq.totalDegree_le.trans hl))
      obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (high_form hb (lt_of_not_ge hl) hq)
      have hd' : homogeneousComponent m Q = Q := (homogeneousComponent_of_mem hq).trans (if_pos rfl)
      rw [← hd',← hc,map_sum]
      exact U.sum_mem fun j _ => component_product (hh j) (hd j) (hm j) ih (c j)
  rw [← sum_homogeneousComponent P]
  exact U.sum_mem fun r _ => he r _ (homogeneousComponent_isHomogeneous _ _)

end Septic.Motions

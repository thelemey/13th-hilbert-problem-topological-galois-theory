import Septic.HamiltonMotion
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Записка 46. На гамильтоновой семёрке метка, отличная от
исходного нуля, может стать нулём только при конечном кратном
полюсе нормировки. Один полюс определяет не более одной метки. -/
namespace Septic
open Finset Polynomial
variable {M : Type} [Field M] [CharZero M] {t x : Label → M} {i : Label}

omit [CharZero M] in
theorem centered_label {a b : M} (hb : b ≠ 0) (h : Hamilton (fun j => a+b*x j))
    (hi : a+b*x i = 0) : 7*x i = ∑ j, x j := by
  have he : 7*a+b*(∑ j, x j) = 0 := by
    simpa [sum_add_distrib,← mul_sum,Label] using h.1
  apply mul_left_cancel₀ hb
  linear_combination 7*hi-he

theorem HamiltonZero.finite_pole (h : HamiltonZero t i) (ht : Hamilton t) (hn : t i ≠ 0) :
    ∃ z, eval z (hessian7 (sevenPolynomial t)) = 0 ∧
      eval z (derivative (hessian7 (sevenPolynomial t))) = 0 ∧
      7*(z-t i)⁻¹ = ∑ j, (z-t j)⁻¹ := by
  obtain ⟨x,⟨a,b,c,d,hd,he⟩,hx,hi⟩ := h
  have hf (j) : x j = fractional a b c d (t j) :=
    (eq_div_iff (he.finite hd j)).mpr ((mul_comm _ _).trans (he j))
  by_cases hc : c = 0
  · subst c
    have hm : a*d ≠ 0 := by simpa using hd
    have h₀ : a/d ≠ 0 := div_ne_zero (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)
    have hh : x = fun j => b/d+a/d*t j := by
      funext j
      rw [hf]
      simp [fractional,div_eq_mul_inv]
      ring
    rw [hh] at hx hi
    have hu := centered_label (x := t) (i := i) h₀ hx hi
    rw [ht.1] at hu
    exact (mul_ne_zero (by norm_num) hn hu).elim
  let z := -d/c
  have hb : (a*d-b*c)/c^2 ≠ 0 := div_ne_zero hd (pow_ne_zero _ hc)
  have he' : x = fun j => a/c+((a*d-b*c)/c^2)*(z-t j)⁻¹ :=
    funext fun j => (hf j).trans (finite_expansion hc (he.finite hd j)).2
  rw [he'] at hx hi
  obtain ⟨h₁,h₂⟩ := Septic.finite_pole (x := t) (z := z)
    (fun j => (finite_expansion (a := a) (b := b) hc (he.finite hd j)).1) hb hx
  exact ⟨z,h₁,h₂,centered_label (x := fun j => (z-t j)⁻¹) (i := i) hb hx hi⟩

omit [CharZero M] in
theorem double_roots_bound {P : M[X]} (hp : P ≠ 0) (B : Finset M)
    (hb : ∀ z ∈ B, eval z P = 0 ∧ eval z (derivative P) = 0) :
    B.card * 2 ≤ P.natDegree := by
  classical
  have hc : B ⊆ P.roots.toFinset := fun z hz =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hb z hz).1)
  have he : ∑ z ∈ B, 2 ≤ ∑ z ∈ B, P.roots.count z := by
    refine sum_le_sum fun z hz => ?_
    rw [count_roots]
    exact (one_lt_rootMultiplicity_iff_isRoot hp).mpr (hb z hz)
  rw [sum_const,nsmul_eq_mul] at he
  refine he.trans ((sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => Nat.zero_le _)).trans ?_)
  rw [Multiset.toFinset_sum_count_eq]
  exact card_roots' _

end Septic

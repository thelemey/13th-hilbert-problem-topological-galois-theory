import Septic.DiagramCubic

/-! Записка 47. Два старших коэффициента произведения при
заданных границах степеней. Допускаются нулевые коэффициенты. -/
namespace Septic.Diagram
open Polynomial Finset
variable {R : Type} [CommRing R] {p q : R[X]} {a b c d : R} {n m : ℕ}

structure LeadingTwo (p : R[X]) (n : ℕ) (a b : R) : Prop where
  bound : p.natDegree ≤ n+1
  top : p.coeff (n+1) = a
  next : p.coeff n = b

theorem LeadingTwo.sub (h : LeadingTwo p n a b) (g : LeadingTwo q n c d) :
    LeadingTwo (p-q) n (a-c) (b-d) :=
  ⟨(natDegree_sub_le p q).trans (max_le h.bound g.bound),
    by rw [coeff_sub,h.top,g.top],by rw [coeff_sub,h.next,g.next]⟩

theorem LeadingTwo.mul (h : LeadingTwo p n a b) (g : LeadingTwo q m c d) :
    LeadingTwo (p*q) (n+m+1) (a*c) (b*c+a*d) := by
  classical
  constructor
  · have := natDegree_mul_le_of_le h.bound g.bound
    convert this using 1
    omega
  · rw [show n+m+1+1 = (n+1)+(m+1) by omega,
      coeff_mul_add_eq_of_natDegree_le h.bound g.bound,h.top,g.top]
  · let S : Finset (ℕ × ℕ) := {(n,m+1),(n+1,m)}
    have hs : S ⊆ antidiagonal (n+m+1) := by
      intro i hi
      simp only [S,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> rw [mem_antidiagonal] <;> simp <;> omega
    rw [coeff_mul,← sum_subset hs]
    · simp [S,h.top,g.top,h.next,g.next]
    · rintro ⟨i,l⟩ hi hl
      rw [mem_antidiagonal] at hi
      simp [S] at hl
      change i + l = _ at hi
      by_cases hh : n+1 < i
      · rw [coeff_eq_zero_of_natDegree_lt (h.bound.trans_lt hh),zero_mul]
      have ht : m+1 < l := by omega
      rw [coeff_eq_zero_of_natDegree_lt (g.bound.trans_lt ht),mul_zero]

end Septic.Diagram

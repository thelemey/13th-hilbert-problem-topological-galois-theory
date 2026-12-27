import Septic.Reduction
import Septic.HamiltonFour

/-! Записка 44, §2. Нормировка конечного набора над произвольным
кольцом нормирования. Одну из координат можно сделать единицей. -/
namespace Septic
open Finset IsLocalRing
variable {M : Type} [Field M] {V : ValuationSubring M}

theorem integral_coordinates {ι : Type} [Fintype ι] (V : ValuationSubring M)
    (x : ι → M) (hx : ∃ i, x i ≠ 0) :
    ∃ (c : M) (u : ι → Resid V), c ≠ 0 ∧ (∀ i, Reduces V (c*x i) (u i)) ∧ ∃ i, u i ≠ 0 := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => V.valuation (x j)) ⟨j,mem_univ _⟩
  have he (k : ι) := (V.valuation_le_iff (x k) (x i)).mp (hi k (mem_univ _))
  choose a ha using he
  have hn : x i ≠ 0 := by
    intro hz
    exact hj ((ha j).symm.trans (by rw [hz,mul_zero]))
  have h (k : ι) : Reduces V ((x i)⁻¹*x k) (residue V (a k)) := by
    refine ⟨a k,?_,rfl⟩
    rw [mul_comm,← div_eq_mul_inv,eq_div_iff hn]
    exact ha k
  refine ⟨(x i)⁻¹,_,inv_ne_zero hn,h,i,?_⟩
  have ht := h i
  rw [inv_mul_cancel₀ hn] at ht
  exact (ht.unique (Reduces.one V)).trans_ne one_ne_zero

theorem Hamilton.scale {x : Label → M} (h : Hamilton x) (c : M) :
    Hamilton (fun i => c*x i) := by
  simp only [Hamilton,mul_pow,← mul_sum,h.1,h.2.1,h.2.2,mul_zero,and_self]

theorem Hamilton.reduce {x : Label → M} (h : Hamilton x) {u : Label → Resid V}
    (hu : ∀ i, Reduces V (x i) (u i)) : Hamilton u := by
  refine ⟨?_,?_,?_⟩
  · have hh := Reduces.sum univ hu
    rw [h.1] at hh
    exact hh.unique (Reduces.zero V)
  · have hh := Reduces.sum univ (fun i => (hu i).pow 2)
    rw [h.2.1] at hh
    exact hh.unique (Reduces.zero V)
  · have hh := Reduces.sum univ (fun i => (hu i).pow 3)
    rw [h.2.2] at hh
    exact hh.unique (Reduces.zero V)

theorem Hamilton.integral {x : Label → M} (h : Hamilton x) (V : ValuationSubring M)
    (hx : ∃ i, x i ≠ 0) :
    ∃ (c : M) (u : Label → Resid V), c ≠ 0 ∧ (∀ i, Reduces V (c*x i) (u i)) ∧
      Hamilton u ∧ ∃ i, u i ≠ 0 := by
  obtain ⟨c,u,hc,hu,hn⟩ := integral_coordinates V x hx
  exact ⟨c,u,hc,hu,(h.scale c).reduce hu,hn⟩

end Septic

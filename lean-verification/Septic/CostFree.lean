import Septic.CostLift

/-! Записка 60. §4. Свободность всех точек выбранного сечения над полем независимых корней. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {u v : Fin m → M} {x y : Fin n → M}
    {s t : Fin (m+1) → M} {e : Fin m ⊕ Fin r ≃ Fin n}

open Equiv in
theorem separate (e : Fin m ⊕ Fin r ≃ Fin n) (a : Fin m) (b : Fin r)
    {i j : Fin n} (h : i ≠ j) :
    ∃ f : Fin m ⊕ Fin r ≃ Fin n, f (.inl a) = i ∧ f (.inr b) = j := by
  let g := e.trans (swap (e (.inl a)) i)
  have he : g (.inl a) = i := swap_apply_left _ _
  have hn : i ≠ g (.inr b) := he ▸ (g.injective.ne (by simp : Sum.inl a ≠ Sum.inr b))
  exact ⟨g.trans (swap (g (.inr b)) j),by
    rw [trans_apply,he,swap_apply_of_ne_of_ne hn h],swap_apply_left _ _⟩

variable {k : Type} [Field k] [CharZero k] [Algebra k M]

theorem Sol.distinct (h : Sol x t) (hi : AlgebraicIndependent k x)
    (e : Fin m ⊕ Fin r ≃ Fin n) (hm : 0 < m) (hr : 0 < r) :
    Function.Injective (cut t ∘ x) := by
  intro i j hij
  by_contra hn
  obtain ⟨f,ha,hb⟩ := separate e ⟨0,hm⟩ ⟨0,hr⟩ hn
  obtain ⟨V,hV,hx⟩ := grid_place hi f
  obtain ⟨w,hw,ht⟩ := h.reduce hx
  have he := cut_reduce ht (hx i)
  change cut t (x i) = cut t (x j) at hij
  rw [hij] at he
  have heq := he.unique (cut_reduce ht (hx j))
  rw [← ha,← hb,grid_left,grid_right,cut_zero,hw.1] at heq
  exact (hw.special.simple hr ⟨0,hm⟩).1 heq

theorem Sol.free (h : Sol x t) (hi : AlgebraicIndependent k x)
    (e : Fin m ⊕ Fin r ≃ Fin n) (hr : 2 ≤ r) :
    (∀ i, cut t (x i) ≠ 0) ∧ invSum (cut t ∘ x) ≠ 0 := by
  obtain ⟨V,hV,hx⟩ := grid_place hi e
  obtain ⟨w,hw,ht⟩ := h.reduce hx
  obtain ⟨hn,hs⟩ := hw.regular hr
  exact ⟨fun i => (cut_reduce ht (hx i)).ne_zero (hn i),
    (Reduces.sum univ fun i => (cut_reduce ht (hx i)).inv (hn i)).ne_zero hs⟩

theorem scalar_free {e : Equiv.Perm (Fin n)} {c : M}
    (hi : Function.Injective x) (hs : invSum x ≠ 0) (h : ∀ i, c*x i = x (e i)) :
    c = 1 ∧ e = 1 := by
  have he := invSum_scale x c
  simp only [h,invSum] at he
  rw [Equiv.sum_comp e (fun i => (x i)⁻¹)] at he
  have hc : c⁻¹ = 1 := mul_right_cancel₀ hs (he.symm.trans (one_mul _).symm)
  rw [inv_eq_one] at hc
  refine ⟨hc,Equiv.ext fun i => hi ?_⟩
  rw [← h,hc,one_mul];rfl

end Septic.Cost

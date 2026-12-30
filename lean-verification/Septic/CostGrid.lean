import Septic.CostCut

/-! Записка 60. §4. Ограничение уравнений на слой с аргументами 1, …, m и r нулями. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {u v : Fin m → M} {x y : Fin n → M}
    {s t : Fin (m+1) → M} {e : Fin m ⊕ Fin r ≃ Fin n}

noncomputable def grid (M : Type) [Field M] (e : Fin m ⊕ Fin r ≃ Fin n) (i : Fin n) : M :=
  Sum.elim (fun a : Fin m => (a.val:M)+1) (fun _ => 0) (e.symm i)

noncomputable def headValues (t : Fin (m+1) → M) (i : Fin m) :=
  cut t ((i.val:M)+1)

theorem grid_left (e : Fin m ⊕ Fin r ≃ Fin n) (i : Fin m) :
    grid M e (e (.inl i)) = (i.val:M)+1 := by simp [grid]

theorem grid_right (e : Fin m ⊕ Fin r ≃ Fin n) (i : Fin r) :
    grid M e (e (.inr i)) = 0 := by simp [grid]

theorem grid_sum (e : Fin m ⊕ Fin r ≃ Fin n) (f : M → M) :
    ∑ i, f (grid M e i) = (∑ i : Fin m, f ((i.val:M)+1)) + r * f 0 := by
  rw [← e.sum_comp (fun i => f (grid M e i)),Fintype.sum_sum_type]
  simp only [grid_left,grid_right,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem Sol.special (h : Sol (grid M e) t) : Special r (headValues t) := by
  intro j
  have he := h.2 j
  change (∑ i, cut t (grid M e i) ^ (j.val+1)) = 0 at he
  rw [grid_sum e (fun a => cut t a ^ (j.val+1)),cut_zero,h.1,one_pow,mul_one] at he
  exact eq_neg_of_add_eq_zero_left he

variable [CharZero M]

theorem head_zero (h : t 0 = 0) (hu : ∀ i, headValues t i = 0) : t = 0 := by
  apply cut_vanish (a:=fun i => (i.val:M))
  · exact fun i j he => Fin.ext (Nat.cast_injective he)
  intro i
  cases i using Fin.cases with
  | zero => simpa [cut_zero] using h
  | succ i => simpa only [Fin.val_succ,Nat.cast_succ,headValues] using hu i

theorem affine (ht : t ≠ 0) (h : Moments m (cut t ∘ grid M e)) : t 0 ≠ 0 := by
  intro hz
  apply ht
  apply head_zero hz
  apply Moments.all_zero
  intro j
  have he := h j
  change (∑ i, cut t (grid M e i) ^ (j.val+1)) = 0 at he
  rw [grid_sum e (fun a => cut t a ^ (j.val+1)),cut_zero,hz,
    zero_pow (Nat.succ_ne_zero _),mul_zero,add_zero] at he
  exact he

theorem Sol.regular (h : Sol (grid M e) t) (hr : 2 ≤ r) :
    (∀ i, cut t (grid M e i) ≠ 0) ∧ invSum (cut t ∘ grid M e) ≠ 0 := by
  constructor
  · intro i
    obtain ⟨a|a,rfl⟩ := e.surjective i
    · rw [grid_left]
      exact h.special.value_ne (by omega) a
    rw [grid_right,cut_zero,h.1]
    exact one_ne_zero
  unfold invSum
  simp only [Function.comp_apply]
  rw [grid_sum e (fun a => (cut t a)⁻¹),cut_zero,h.1,inv_one,mul_one]
  exact h.special.invSum_ne hr

end Septic.Cost

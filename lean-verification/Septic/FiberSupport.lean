import Septic.PlaceOrder
import Septic.BranchFiber

/-! Записка 45, лемма 2. В одной точке может встретиться не более
одного отмеченного значения каждой функции. Полюс вычитается при
сравнении порядков двух разных слоёв. -/
namespace Septic
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰} {t : Label → M} {p : M}

def SeparatedValues (v : Valuation M ℤᵐ⁰) (t : Label → M) : Prop :=
  ∀ i j, i ≠ j → v (t i - t j) = 1

theorem SeparatedValues.unique (h : SeparatedValues v t) (hp : ∀ i, t i-p ≠ 0)
    {i j : Label} (hi : fiberMult v p (t i) ≠ 0) (hj : fiberMult v p (t j) ≠ 0) :
    i = j := by
  by_contra hn
  unfold fiberMult at hi hj
  have ha := (order_pos v (hp i)).mp (by omega)
  have hb := (order_pos v (hp j)).mp (by omega)
  have he := (v.map_sub (t i-p) (t j-p)).trans_lt (max_lt ha hb)
  rw [sub_sub_sub_cancel_right,h i j hn] at he
  exact lt_irrefl _ he

theorem SeparatedValues.support (h : SeparatedValues v t) (hp : ∀ i, t i-p ≠ 0) :
    ∃ i : Label, ∀ j, j ≠ i → fiberMult v p (t j) = 0 := by
  by_cases he : ∃ i, fiberMult v p (t i) ≠ 0
  · obtain ⟨i,hi⟩ := he
    exact ⟨i,fun j hj => Classical.byContradiction fun hn => hj (h.unique hp hn hi)⟩
  · push Not at he
    exact ⟨0,fun j _ => he j⟩

theorem SeparatedValues.pole (h : SeparatedValues v t) (hp : ∀ i, t i-p ≠ 0)
    {i : Label} (hi : placeOrder v (t i-p) < 0) (j : Label) :
    placeOrder v (t j-p) = placeOrder v (t i-p) := by
  by_cases he : j = i
  · rw [he]
  have hu : v ((t j-p)-(t i-p)) < v (t i-p) := by
    rw [sub_sub_sub_cancel_right,h j i he]
    exact (order_neg v (hp i)).mp hi
  rw [placeOrder,placeOrder,v.map_eq_of_sub_lt hu]

theorem SeparatedValues.difference (h : SeparatedValues v t) (hp : ∀ i, t i-p ≠ 0)
    (i j : Label) :
    (fiberMult v p (t i) : ℤ) - fiberMult v p (t j) =
      placeOrder v (t i-p) - placeOrder v (t j-p) := by
  unfold fiberMult
  by_cases hi : placeOrder v (t i-p) < 0
  · rw [h.pole hp hi j]
    omega
  by_cases hj : placeOrder v (t j-p) < 0
  · rw [h.pole hp hj i]
    omega
  omega

end Septic

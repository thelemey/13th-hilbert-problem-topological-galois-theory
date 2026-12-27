import Septic.ProfileAtPlace

/-! Записка 45, §6. Восстановление кратностей через одни
отношения квадратов. Для каждой метки берём максимум по второй. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}

noncomputable def ratioOrder (v : Valuation M ℤᵐ⁰) (y : Label → M) (i j : Label) :=
  placeOrder v (1 - (y j / y i)^2)

namespace BranchFiber
variable (h : BranchFiber y t p q s)
include h

theorem diff_ratio (i j : Label) :
    1 - (y j / y i)^2 = ((p-q)*(t i-t j))/((t i-p)*(t j-q)) := by
  rw [h.ratio]
  field_simp [h.left i,h.right j]
  ring

theorem ratio_order (ht : ∀ i, v (t i) ≤ 1) (hv : SeparatedValues v t)
    {i j : Label} (hne : i ≠ j) :
    ratioOrder v y i j = diagonalOrder v p q - fiberMult v p (t i) - fiberMult v q (t j) := by
  have hh := sub_ne_zero.mpr h.distinct
  have hi := sub_ne_zero.mpr (h.inj.ne hne)
  rw [ratioOrder,h.diff_ratio,
    order_div v (mul_ne_zero hh hi) (mul_ne_zero (h.left i) (h.right j)),
    order_mul v hh hi,order_mul v (h.left i) (h.right j),order_of_unit v (hv _ _ hne),
    diagonalOrder,fiber_order v (ht i),fiber_order v (ht j)]
  ring

theorem max_ratio (ht : ∀ i, v (t i) ≤ 1) (hv : SeparatedValues v t) (i : Label) :
    IsGreatest {m : ℤ | ∃ j, i ≠ j ∧ ratioOrder v y i j = m}
      (diagonalOrder v p q - fiberMult v p (t i)) := by
  constructor
  · obtain ⟨l,hl⟩ := hv.support h.right
    have he : ∀ i l : Label, ∃ j, i ≠ j ∧ j ≠ l := by decide
    obtain ⟨j,hij,hj⟩ := he i l
    exact ⟨j,hij,by rw [h.ratio_order ht hv hij,hl _ hj,Nat.cast_zero,sub_zero]⟩
  · rintro m ⟨j,hij,rfl⟩
    rw [h.ratio_order ht hv hij]
    exact sub_le_self _ (by omega)

theorem max_all (ht : ∀ i, v (t i) ≤ 1) (hv : SeparatedValues v t) :
    IsGreatest {m : ℤ | ∃ i j, i ≠ j ∧ ratioOrder v y i j = m} (diagonalOrder v p q) := by
  constructor
  · obtain ⟨i,hi,_⟩ := h.free_label hv
    obtain ⟨j,hij,he⟩ := (h.max_ratio ht hv i).1
    exact ⟨i,j,hij,by simpa only [hi,Nat.cast_zero,sub_zero] using he⟩
  · rintro m ⟨i,j,hij,rfl⟩
    rw [h.ratio_order ht hv hij]
    omega

end BranchFiber
end Septic

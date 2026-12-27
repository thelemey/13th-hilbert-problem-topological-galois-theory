import Septic.PlacePole
import Septic.SevenFibers

/-! Записка 45, формула (3). Общий порядок семи координат
вычисляется по любой метке, которую не задевают p и q. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}

def fiberVector (y t : Label → M) (q : M) (i : Label) := y i*(t i-q)

noncomputable def commonOrder (v : Valuation M ℤᵐ⁰) (w : Label → M) : ℤ :=
  univ.inf' univ_nonempty (fun i => placeOrder v (w i))

theorem BranchFiber.coordinate_order (h : BranchFiber y t p q s)
    (ht : ∀ i, v (t i) ≤ 1) (i : Label) :
    2 * placeOrder v (fiberVector y t q i) =
      placeOrder v s - poleOrder v p - poleOrder v q +
      fiberMult v p (t i) + fiberMult v q (t i) := by
  have hn := mul_ne_zero (h.nonzero i) (h.right i)
  unfold fiberVector
  rw [← order_square v hn,h.seven_squares,order_mul v h.scale (mul_ne_zero (h.left i) (h.right i)),
    order_mul v (h.left i) (h.right i),fiber_order v (ht i),fiber_order v (ht i)]
  omega

theorem BranchFiber.free_label (h : BranchFiber y t p q s) (hv : SeparatedValues v t) :
    ∃ i, fiberMult v p (t i) = 0 ∧ fiberMult v q (t i) = 0 := by
  obtain ⟨a,ha⟩ := hv.support h.left
  obtain ⟨b,hb⟩ := hv.support h.right
  have he : ∀ a b : Label, ∃ i, i ≠ a ∧ i ≠ b := by decide
  obtain ⟨i,hi,hj⟩ := he a b
  exact ⟨i,ha _ hi,hb _ hj⟩

theorem BranchFiber.common_order (h : BranchFiber y t p q s)
    (ht : ∀ i, v (t i) ≤ 1) (hv : SeparatedValues v t) :
    2 * commonOrder v (fiberVector y t q) =
      placeOrder v s - poleOrder v p - poleOrder v q := by
  obtain ⟨i,hp,hq⟩ := h.free_label hv
  have he := h.coordinate_order ht i
  rw [hp,hq] at he
  have hm : commonOrder v (fiberVector y t q) = placeOrder v (fiberVector y t q i) := by
    unfold commonOrder
    apply le_antisymm (inf'_le _ (mem_univ i))
    apply le_inf'
    intro j _
    have hj := h.coordinate_order ht j
    omega
  rw [hm]
  omega

end Septic

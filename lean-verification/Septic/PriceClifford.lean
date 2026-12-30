import Septic.PriceRelativeGaps
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! Записка 58. §7. Неравенство Клиффорда через сложение порядков с относительными лакунами. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
open IntermediateField
open scoped IntermediateField
variable {b : D} {w : Point k D}
variable {v : Valuation D ℤᵐ⁰} {i j : ℕ}

open scoped Pointwise

theorem jump_plus_missing (hi : i ∈ jumps (divisorSpace k f) f w m)
    (hj : j ∈ missingOrders f w n) : IsGap k w.val (i+j) := by
  obtain ⟨x,hx,h₀,he⟩ := (mem_filter.mp hi).2
  obtain ⟨hu,hn⟩ := mem_filter.mp hj
  have hp := (mem_Icc.mp hu).1
  refine ⟨by omega,?_⟩
  rintro ⟨y,hy,hv,ht⟩
  refine hn ⟨x*y,mul_ne_zero h₀ hy,?_,?_⟩
  · rw [order_mul _ h₀ hy,hv]
    omega
  intro v hv' hne
  have hs : 0 ≤ placeOrder v x + f v := (mem_series h₀).mp hx ⟨v,hv'⟩
  have hh := order_nonneg _ (ht v hv' hne)
  rw [order_mul _ h₀ hy]
  omega

variable [CharZero D] [IsAlgClosed k]

theorem missing_upper (h : CurveField k D)
    (ha : (jumps (divisorSpace k f) f w m).Nonempty) (hb : (missingOrders f w n).Nonempty) :
    (jumps (divisorSpace k f) f w m).card + (missingOrders f w n).card ≤ gapGenus k D + 1 := by
  let L := (h.finite_gaps w.property).toFinset
  have hs : jumps (divisorSpace k f) f w m + missingOrders f w n ⊆ L := by
    intro z hz
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp hz
    exact (h.finite_gaps w.property).mem_toFinset.mpr (jump_plus_missing hi hj)
  have he : gapGenus k D = L.card := (h.genus_eq w.property).trans
    (Set.ncard_eq_toFinset_card _ (h.finite_gaps w.property))
  have := (cauchy_davenport_add_of_linearOrder_isCancelAdd ha hb).trans (card_le_card hs)
  omega

/-- Для любого дивизора, в том числе неэффективного, скомбинированы обе оценки. -/
theorem clifford (h : CurveField k D) (hd : Degree k f m) :
    finrank k (divisorSpace k f) + gapGenus k D ≤ m+1 ∨
    2 * finrank k (divisorSpace k f) ≤ m+2 := by
  obtain ⟨v,hv⟩ := h.has_place
  let w : Point k D := ⟨v,hv⟩
  have he := (jump_dimension h hd (le_refl (divisorSpace k f)) w).2
  by_cases ha : (jumps (divisorSpace k f) f w m).Nonempty
  · obtain ⟨i,hi⟩ := ha
    obtain ⟨b,hb,hn,_⟩ := (mem_filter.mp hi).2
    let n := (h.finite_gaps w.property).toFinset.sup id
    have ht (i) (hi : IsGap k w.val i) : i ≤ n :=
      le_sup (f:=id) ((h.finite_gaps w.property).mem_toFinset.mpr hi)
    have hl := missing_lower h hd hb hn ht
    by_cases hm : (missingOrders f w n).Nonempty
    · have := missing_upper h (m:=m) ⟨i,hi⟩ hm
      omega
    rw [not_nonempty_iff_eq_empty.mp hm,card_empty] at hl
    omega
  rw [not_nonempty_iff_eq_empty.mp ha,card_empty] at he
  omega

theorem clifford_small (h : CurveField k D) (hd : Degree k f m) (hg : m ≤ gapGenus k D) :
    2 * finrank k (divisorSpace k f) ≤ m+2 := by
  have := clifford h hd
  omega

end Septic.Price

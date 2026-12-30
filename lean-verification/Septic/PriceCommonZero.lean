import Septic.PricePencil
import Septic.PriceSectionZeros
import Septic.RationalGenusZero

/-! Записка 58. §5. Общий нуль уменьшает степень отображения на прямую. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
open IntermediateField
open scoped IntermediateField
variable {b : D} {w : Point k D}
variable [CharZero D] [IsAlgClosed k]

theorem common_zero_degree (h : CurveField k D)
    (hd : Degree k f m) (ha : a ∈ divisorSpace k f) (hb : b ∈ divisorSpace k f)
    (ht : Transcendental k (a/b))
    (hw₁ : 0 < zeros f a w) (hw₂ : 0 < zeros f b w) : finrank k⟮a/b⟯ D < m := by
  have hn : a/b ≠ 0 := fun he => ht (he.symm ▸ isAlgebraic_zero)
  have h₀ : a ≠ 0 := fun he => hn (by rw [he,zero_div])
  have h₁ : b ≠ 0 := fun he => hn (by rw [he,div_zero])
  obtain ⟨S,hS,he⟩ := hd
  obtain ⟨R,hR,hr⟩ := h.support {a/b,b}
  let U := insert w.val (S ∪ R)
  have hu (v) (hv : v ∈ U) : CurvePlace k v := by
    rcases mem_insert.mp hv with rfl|hs
    · exact w.property
    exact (mem_union.mp hs).elim (hS.valid v) (hR v)
  have hc : Pic.Support k f U := ⟨hu,fun w hw => mem_insert_of_mem (mem_union_left _ (hS.cover _ hw))⟩
  have hx (x) (hm : x ∈ ({a/b,b} : Finset D)) : Supported k U x :=
    fun w hw hn => mem_insert_of_mem (mem_union_right _ (hr x hm w hw hn))
  have hh (w) (hw : w ∈ U) :
      (poleOrder w (a/b) : ℤ) ≤ placeOrder w b + f w := by
    have hl : 0 ≤ placeOrder w a + f w := (mem_series h₀).mp ha ⟨w,hu w hw⟩
    have hy : 0 ≤ placeOrder w b + f w := (mem_series h₁).mp hb ⟨w,hu w hw⟩
    rw [poleOrder,order_div w h₀ h₁]
    omega
  have hs : (poleOrder w.val (a/b) : ℤ) < placeOrder w.val b + f w.val := by
    unfold zeros at hw₁ hw₂
    rw [poleOrder,order_div w.val h₀ h₁]
    omega
  have hl := sum_lt_sum hh ⟨w.val,mem_insert_self ..,hs⟩
  rw [sum_add_distrib,h.sum hu (hx b (by simp)),hc.sum hS,zero_add,he,← Nat.cast_sum] at hl
  rw [← h.degree hu (hx (a/b) (by simp)) ht]
  exact_mod_cast (show ((mapDegree U id (a/b) : ℕ) : ℤ) < (m : ℤ) from hl)

theorem proportional_at_zero (h : CurveField k D)
    (hd : Degree k f m) (hm : m ≤ 2) (hg : m = 1 ∨ 0 < gapGenus k D)
    (ha : a ∈ divisorSpace k f) (hb : b ∈ divisorSpace k f) (hn : b ≠ 0)
    (hw₁ : 0 < zeros f a w) (hw₂ : 0 < zeros f b w) : ∃ c : k, a = c • b := by
  by_contra! hi
  have ht := transcendental_ratio hn hi
  letI := finite_parameter h.fg h.trdeg ht
  have hp : 0 < finrank k⟮a/b⟯ D := finrank_pos
  have hh := common_zero_degree h hd ha hb ht hw₁ hw₂
  obtain ⟨v,hv,ho⟩ := h.pole_exists ht
  have hx := h.exhaust_poles ht hv (by decide : 0 < 1)
    (show finrank k⟮a/b⟯ D ≤ 1 by omega) (by omega)
  exact Pic.no_simple_pole h (by omega) hv hx

end Septic.Price

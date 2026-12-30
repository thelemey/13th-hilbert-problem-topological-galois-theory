import Septic.PriceDivisorSpace

/-! Записка 58. §3. Полюса отношения двух сечений ограничены дивизором нулей знаменателя. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
open IntermediateField
open scoped IntermediateField
variable {b : D} {H : Type} [Group H] [Finite H] {τ : H →* (D ≃ₐ[k] D)}

theorem pencil_degree [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hd : Degree k f m) (ha : a ∈ divisorSpace k f) (hb : b ∈ divisorSpace k f)
    (ht : Transcendental k (a/b)) : finrank k⟮a/b⟯ D ≤ m := by
  have hn : a/b ≠ 0 := fun he => ht (he.symm ▸ isAlgebraic_zero)
  have h₀ : a ≠ 0 := fun he => hn (by rw [he,zero_div])
  have h₁ : b ≠ 0 := fun he => hn (by rw [he,div_zero])
  obtain ⟨S,hS,he⟩ := hd
  obtain ⟨R,hR,hr⟩ := h.support {a/b,b}
  let U := S ∪ R
  have hu (w) (hw : w ∈ U) : CurvePlace k w :=
    (mem_union.mp hw).elim (hS.valid w) (hR w)
  have hc : Pic.Support k f U := ⟨hu,fun w hw => mem_union_left _ (hS.cover _ hw)⟩
  have hx (x) (hm : x ∈ ({a/b,b} : Finset D)) : Supported k U x :=
    fun w hw hn => mem_union_right _ (hr x hm w hw hn)
  have hh (w) (hw : w ∈ U) :
      (poleOrder w (a/b) : ℤ) ≤ placeOrder w b + f w := by
    have hl : 0 ≤ placeOrder w a + f w := (mem_series h₀).mp ha ⟨w,hu w hw⟩
    have hy : 0 ≤ placeOrder w b + f w := (mem_series h₁).mp hb ⟨w,hu w hw⟩
    rw [poleOrder,order_div w h₀ h₁]
    omega
  have hl := sum_le_sum hh
  rw [sum_add_distrib,h.sum hu (hx b (by simp)),hc.sum hS,zero_add,he,← Nat.cast_sum] at hl
  rw [← h.degree hu (hx (a/b) (by simp)) ht]
  exact_mod_cast (show ((mapDegree U id (a/b) : ℕ) : ℤ) ≤ (m : ℤ) from hl)

theorem transcendental_ratio [IsAlgClosed k] (hb : b ≠ 0)
    (hi : ∀ c : k, a ≠ c • b) : Transcendental k (a/b) := by
  intro ht
  have hm := mem_algebraicClosure_iff.mpr ht
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k D)] at hm
  obtain ⟨c,hc⟩ := mem_bot.mp hm
  exact hi c (by rw [Algebra.smul_def,hc,div_mul_cancel₀ _ hb])

end Septic.Price

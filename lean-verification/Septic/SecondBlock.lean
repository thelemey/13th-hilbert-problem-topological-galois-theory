import Septic.RadicalSigns
import Septic.RatioField

/-! Записка 43, §6. Вторая семёрка остаётся независимой
после присоединения отношений первой. -/
namespace Septic
open Finset IntermediateField

variable {F N Ω : Type} [Field F] [Field N] [Field Ω] [Algebra F Ω]
    {x y : Label → Ω} {a b : Label → F}

theorem IndependentSquares.first (h : IndependentSquares (Sum.elim a b)) :
    IndependentSquares a := by
  intro s hs
  have he := h (s.disjSum (∅ : Finset Label)) (by simp [hs])
  simpa only [prod_sumElim,prod_empty,mul_one] using he

theorem IndependentSquares.second (h : IndependentSquares (Sum.elim a b)) :
    IndependentSquares b := by
  intro s hs
  have he := h ((∅ : Finset Label).disjSum s) (by simp [hs])
  simpa only [prod_sumElim,prod_empty,one_mul] using he

theorem fix_ratios (σ : Ω ≃ₐ[F] Ω) (hx : ∀ i, σ (x i) = x i)
    {z : Ω} (hz : z ∈ ratioField F x) : σ z = z := by
  refine adjoin_induction F (p := fun y _ => σ y = y) ?_ σ.commutes ?_ ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩
    rw [sixRatios,map_div₀,hx,hx]
  · intro _ _ _ _ h₁ h₂
    rw [map_add,h₁,h₂]
  · intro _ _ h
    rw [map_inv₀,h]
  · intro _ _ _ _ h₁ h₂
    rw [map_mul,h₁,h₂]

theorem second_block [CharZero F] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    (h : IndependentSquares (Sum.elim a b)) (hx : ∀ i, x i ^ 2 = algebraMap F Ω (a i))
    (hy : ∀ i, y i ^ 2 = algebraMap F Ω (b i)) (j : N →+* Ω)
    (hj : ∀ z, j z ∈ ratioField F x) {c : Label → N} (hc : ∀ i, j (c i) = algebraMap F Ω (b i)) :
    IndependentSquares c := by
  intro s hs
  obtain ⟨i,hi⟩ := hs
  have hw (l) : Sum.elim x y l ^ 2 = algebraMap F Ω (Sum.elim a b l) := by
    cases l with
    | inl l => exact hx l
    | inr l => exact hy l
  obtain ⟨σ,hσ,hf⟩ := radical_sign h hw (.inr i)
  have he : σ (∏ l ∈ s, y l) = -(∏ l ∈ s, y l) := by
    have hu : σ (y i) = -y i := hσ
    rw [← mul_prod_erase s y hi,map_mul,hu,map_prod,neg_mul]
    congr 2
    exact prod_congr rfl fun l hl => hf (.inr l)
      (fun hh => (mem_erase.mp hl).1 (Sum.inr.inj hh))
  have hn : (∏ l ∈ s, y l) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro l _ hl
    have he' := hy l
    rw [hl,zero_pow (by decide : 2 ≠ 0)] at he'
    exact (map_ne_zero _).mpr (h.second.ne l) he'.symm
  rintro ⟨v,hv⟩
  have hh : (∏ l ∈ s, y l) ^ 2 = j v ^ 2 := by
    rw [← prod_pow,pow_two,← map_mul,← hv,map_prod]
    exact prod_congr rfl fun l _ => (hy l).trans (hc l).symm
  have hfix := fix_ratios σ (x := x) (fun l => hf (.inl l) (by simp)) (hj v)
  have hs' : σ (∏ l ∈ s, y l) = ∏ l ∈ s, y l := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with h'|h'
    · rw [h',hfix]
    · rw [h',map_neg,hfix]
  exact mul_ne_zero (two_ne_zero : (2:Ω) ≠ 0) hn (by
    rw [two_mul,← eq_neg_iff_add_eq_zero]
    exact hs'.symm.trans he)

end Septic

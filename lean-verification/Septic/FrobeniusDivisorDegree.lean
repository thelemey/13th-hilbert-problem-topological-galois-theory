import Septic.FrobeniusDivisor
import Septic.FrobeniusLocal

/-! Записка 54. §4. Полная степень слоя произвольной функции, в том числе несепарабельной. -/
namespace Septic.Frobenius
open Finset Polynomial IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [IsAlgClosed F] [Field M] [CharP M 17] [Algebra F M]
    {x : M} {v : Valuation M ℤᵐ⁰}

variable (h : CurveField F M)
include h

theorem divisor_degree (hx : Transcendental F x) :
    ∃ S : Finset (Valuation M ℤᵐ⁰),
      (∀ v, v ∈ S ↔ CurvePlace F v ∧ v x < 1) ∧
      ∑ v ∈ S, placeOrder v x = (Module.finrank F⟮x⟯ M : ℤ) := by
  generalize hd : Module.finrank F⟮x⟯ M = m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases hn : x ∉ pBase F M
    · rw [← hd]
      exact separable_zero h hn
    obtain ⟨y,_,rfl⟩ := mem_powers.mp (not_not.mp hn)
    have hy : Transcendental F y := fun he => hx (he.pow 17)
    letI := finite_parameter h.fg h.trdeg hy
    rw [power_tower hy] at hd
    have hu : 0 < Module.finrank F⟮y⟯ M := Module.finrank_pos
    obtain ⟨S,hs,hh⟩ := ih _ (by omega : Module.finrank F⟮y⟯ M < m) hy rfl
    refine ⟨S,fun v => ?_,?_⟩
    · rw [hs,map_pow]
      exact and_congr_right' ⟨fun h => pow_lt_one₀ zero_le' h (by decide : (17:ℕ) ≠ 0),
        fun h => lt_of_not_ge fun hl => h.not_ge (one_le_pow₀ hl)⟩
    · have he (v : Valuation M ℤᵐ⁰) : placeOrder v (y^17) = 17 * placeOrder v y := by
        rw [p_order,Nat.cast_ofNat]
      simp only [he,← mul_sum,hh,← hd,Nat.cast_mul,Nat.cast_ofNat]

theorem pole_exists (hx : Transcendental F x) :
    ∃ v, CurvePlace F v ∧ 1 < v x := by
  have ht := inverse_transcendental hx
  letI := finite_parameter h.fg h.trdeg ht
  obtain ⟨S,hs,he⟩ := divisor_degree h ht
  have hp : 0 < Module.finrank F⟮x⁻¹⟯ M := Module.finrank_pos
  have hn : S.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at he
    omega
  obtain ⟨v,hv⟩ := hn
  obtain ⟨hv,hu⟩ := (hs v).mp hv
  have hx' : x ≠ 0 := by rintro rfl;exact hx isAlgebraic_zero
  have ho := (order_pos v (inv_ne_zero hx')).mpr hu
  rw [inv_order] at ho
  exact ⟨v,hv,lt_of_not_ge (fun hh => by have := order_nonneg _ hh;omega)⟩

theorem no_poles (hh : ∀ v, CurvePlace F v → v x ≤ 1) :
    ∃ c : F, algebraMap F M c = x := by
  by_cases ha : IsAlgebraic F x
  · have hm := mem_algebraicClosure_iff.mpr ha
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F M)] at hm
    exact mem_bot.mp hm
  obtain ⟨v,hv,hp⟩ := pole_exists h ha
  exact (hp.not_ge (hh v hv)).elim

end Septic.Frobenius

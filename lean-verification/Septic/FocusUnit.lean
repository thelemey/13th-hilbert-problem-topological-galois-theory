import Septic.AffinePlaces
import Septic.MovingPoles

/-! Записка 49, §7. Функция с заданным порядком в одном месте и занулением на остальных местах конечного набора. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {w : Valuation M ℤᵐ⁰} {R : Subalgebra F M} {S : Finset (Valuation M ℤᵐ⁰)}

theorem AffineAt.distinguish (hv : CurvePlace F v) (hw : CurvePlace F w)
    (h : AffineAt R v) (h' : AffineAt R w) (hne : v ≠ w) :
    ∃ c ∈ R, v c = 1 ∧ w c < 1 := by
  by_contra! hh
  apply hne
  apply normalized_unique hv.1 hw.1
  intro t ht
  obtain ⟨b,hb,c,hc,hu,he⟩ := h.2 t ht
  rw [he,w.map_div]
  exact div_le_one_of_le₀ ((h'.1 _ hb).trans (hh _ hc hu)) zero_le'

theorem AffineAt.kill (hv : CurvePlace F v) (hw : CurvePlace F w)
    (h : AffineAt R v) (h' : AffineAt R w) (hne : v ≠ w) (a : M) :
    ∃ t ∈ R, v t = 1 ∧ w (a*t) < 1 := by
  obtain ⟨c,hc,hu,he⟩ := h.distinguish hv hw h' hne
  have hn : c ≠ 0 := by intro hz; rw [hz,map_zero] at hu; exact zero_ne_one hu
  let m := (-placeOrder w a).toNat + 1
  refine ⟨c^m,R.pow_mem hc _,by rw [map_pow,hu,one_pow],?_⟩
  by_cases ha : a = 0
  · rw [ha,zero_mul,map_zero]; exact zero_lt_one
  apply (order_pos w (mul_ne_zero ha (pow_ne_zero _ hn))).mp
  rw [order_mul _ ha (pow_ne_zero _ hn),order_power]
  have hl := Int.mul_le_mul_of_nonneg_left ((order_pos w hn).mpr he : 1 ≤ placeOrder w c)
    (Int.natCast_nonneg m)
  rw [zero_add,mul_one] at hl
  unfold m at *
  omega

theorem AffineAt.focus (hv : CurvePlace F v) (h : AffineAt R v)
    (hs : ∀ w ∈ S, CurvePlace F w ∧ AffineAt R w) (ha : 1 ≤ v a) :
    ∃ t ∈ R, v (a*t) = 1 ∧ ∀ w ∈ S, w ≠ v → w (a*t) < 1 := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨b,hb,c,_,hc,he⟩ := h.2 (a⁻¹) (by rw [v.map_inv]; exact inv_le_one_of_one_le₀ ha)
    have hc' : c ≠ 0 := by intro hz; rw [hz,map_zero] at hc; exact zero_ne_one hc
    have ha' : a ≠ 0 := by intro hz; rw [hz,map_zero] at ha; exact (not_le_of_gt zero_lt_one) ha
    have hh : a*b = c := by rw [← (eq_div_iff hc').mp he,← mul_assoc,mul_inv_cancel₀ ha',one_mul]
    exact ⟨b,hb,hh.symm ▸ hc,by simp⟩
  | @insert w T _ ih =>
    obtain ⟨b,hb,hu,hb'⟩ := ih (fun u hu => hs u (mem_insert_of_mem hu))
    by_cases hw : w = v
    · exact ⟨b,hb,hu,fun u h' he => hb' u ((mem_insert.mp h').resolve_left
        (fun hh => he (hh.trans hw))) he⟩
    obtain ⟨hw',h'⟩ := hs w (mem_insert_self _ _)
    obtain ⟨c,hc,he,hl⟩ := h.kill hv hw' h' (Ne.symm hw) (a*b)
    refine ⟨b*c,R.mul_mem hb hc,by rw [← mul_assoc,map_mul,hu,he,one_mul],?_⟩
    intro u hu' hn
    rw [← mul_assoc]
    rcases mem_insert.mp hu' with rfl|ht
    · exact hl
    rw [map_mul,mul_comm]
    exact mul_lt_one_of_nonneg_of_lt_one_right ((hs u hu').2.1 c hc) zero_le' (hb' u ht hn)

end Septic

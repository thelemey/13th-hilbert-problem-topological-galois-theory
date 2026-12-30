import Septic.PriceSmallDefect
import Septic.PriceActionSignature

/-! Записка 58. §§7–8. Оценка рода для нарушения (3) с исключением родов нуль и один. -/
namespace Septic.Price
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G] [Finite G]
    [CharZero k] [CharZero M] [IsAlgClosed k] {τ : G →* (M ≃ₐ[k] M)} {m : ℕ}

theorem Bundle.hurwitz (h : CurveField k M) (hi : Function.Injective τ)
    (ho : ∀ g : G, orderOf g ≤ 12) (hp : 0 < m) (hl : 30*m < Nat.card G)
    (hb : Bundle τ m) : 84 + Nat.card G ≤ 84 * gapGenus k M := by
  obtain ⟨g₀,es,hr,he,hd⟩ := action_signature h hi
  have hh (e) (ha : e ∈ es) : 2 ≤ e ∧ e ≤ 12 ∧ e ∣ Nat.card G := by
    obtain ⟨hu,g,rfl⟩ := he e ha
    exact ⟨hu,ho g,orderOf_dvd_natCard g⟩
  have hu : joinOrders es ∣ Nat.card G :=
    joinOrders_dvd.mpr fun e ha => (hh e ha).2.2
  have hn := Nat.pos_of_dvd_of_pos hu Nat.card_pos
  by_contra! hlow
  have hx := small_defect (by omega : 24 < Nat.card G)
    (fun e ha => ⟨(hh e ha).1,(hh e ha).2.1⟩) hr hlow
  have hw := (Nat.le_of_dvd (Nat.mul_pos hp hn) (hd m hb)).trans (Nat.mul_le_mul_left m hx)
  rw [mul_comm m] at hw
  exact hl.not_ge hw

theorem Bundle.genus_ge_two (h : CurveField k M) (hi : Function.Injective τ)
    (ho : ∀ g : G, orderOf g ≤ 12) (hp : 0 < m) (hl : 30*m < Nat.card G)
    (hb : Bundle τ m) : 2 ≤ gapGenus k M := by
  have := hb.hurwitz h hi ho hp hl
  omega

end Septic.Price

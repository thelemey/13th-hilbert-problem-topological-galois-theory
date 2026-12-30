import Septic.PriceNoStableLine
import Septic.PriceJMAlternating

/-! Записка 58. §§8–9. Прямая стабилизатора исключает обе оставшиеся группы. -/
namespace Septic.Price
open Finset Module Equiv
open scoped Classical WithZero
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {f : Valuation D ℤᵐ⁰ → ℤ} {m r : ℕ}
variable [Finite G] [IsAlgClosed k] [CharZero k] [CharZero D]

theorem no_sym_seven (e : G ≃* Perm Label) (h : CurveField k D)
    (hi : Function.Injective τ) (hp : 0 < m) (hl : m < 120) (hb : Bundle τ m) : False := by
  obtain ⟨f,hd,hs,hv,hfin⟩ := hb.system h
  let ρ := (seriesAction hs).comp e.symm.toMonoidHom
  have hh := s7_sections e h hi hd hs hl
  obtain ⟨v,hn,he⟩ := JM.line_on_six ρ (Or.inl (by omega))
  have hc : Nat.card (Perm (Fin 6)) = 720 := by rw [Nat.card_perm,Nat.card_fin];decide
  exact hs.no_signed_line (e.symm.toMonoidHom.comp JM.stabilizer)
    (e.symm.injective.comp JM.stabilizer_inj) h hi six_orders hp (by omega) hd hn he

theorem no_alt_seven (e : G ≃* A7) (h : CurveField k D)
    (hi : Function.Injective τ) (hp : 0 < m) (hl : m < 60) (hb : Bundle τ m) : False := by
  obtain ⟨f,hd,hs,hv,hfin⟩ := hb.system h
  let ρ := (seriesAction hs).comp e.symm.toMonoidHom
  have hh := a7_sections e h hi hd hs hl
  obtain ⟨ι,v,hι,hn,he⟩ := JM.alternating_line ρ (by omega)
  have hc : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup,Nat.card_fin];decide
  have ho (g : alternatingGroup (Fin 6)) : orderOf g ≤ 6 := by
    rw [← Subgroup.orderOf_coe]
    exact six_orders _
  exact hs.no_signed_line (e.symm.toMonoidHom.comp ι)
    (e.symm.injective.comp hι) h hi ho hp (by omega) hd hn he

end Septic.Price

import Septic.PriceSevenRestriction
import Septic.PriceGeneral

/-! Записка 58. §§2–7. Сведение от произвольного нетривиального линейного источника непосредственно к списку ветвей. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {G : Type} [Group G] [Finite G] [Algebra k P]
    {j : P →ₐ[k] Ω} {ρ : G →* (P ≃ₐ[k] P)}
variable {n : ℕ} {x : Fin n → P} {f : GroupAt j E →* G}

set_option maxHeartbeats 800000 in
theorem failure_cases [IsAlgClosed k] [CharZero k] [CharZero Ω]
    {r c : ℕ} (hr : (r = 6 ∧ c = 30) ∨ (r = 7 ∧ c = 42))
    {σ : G →* Equiv.Perm (Fin r)} (hσ : Function.Injective σ)
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hd : FullDescent ρ j he 1) (hbad : c * extensionDegree (base ρ j) E < Nat.card G) :
    0 < sheets j E ∧ c * sheets j E < Nat.card (GroupAt j E) ∧
    Remaining (GroupAt j E) (sheets j E) ∧
    ∃ (φ : GroupAt j E →* G) (U : IntermediateField k (joinField j E)),
      Function.Injective φ ∧ Compatible ρ φ ∧ PriceFormula ρ j E φ.range ∧ Component E U ∧
      ∃ τ : GroupAt j E →* (U ≃ₐ[k] U), Function.Injective τ ∧
        Over (downstairs (M:=joinField j E) (B:=E) k) τ ∧ Bundle τ (sheets j E) := by
  obtain ⟨_,hm,hs,φ,hφ,hc,hh,h⟩ := reduction hu he hp hd
  rcases h with ⟨_,hb⟩|⟨U,hU⟩
  · have hc' : 0 < c := by omega
    exact (hbad.not_ge (hb.trans (Nat.le_mul_of_pos_left _ hc'))).elim
  have hw : c * sheets j E < Nat.card (GroupAt j E) := by
    rw [hh.degree,mul_left_comm,← φ.range.index_mul_card] at hbad
    rw [Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv]
    exact lt_of_not_ge fun hge => hbad.not_ge (Nat.mul_le_mul_left _ hge)
  obtain ⟨τ,hτ,ho,hb⟩ := hc.bundle hi ht hl hs hU
  have hf : Function.Injective (σ.comp φ) := hσ.comp hφ
  exact ⟨hs,hw,restrictions hr hf hs hw (hb.divides hU.curve hτ),
    φ,U,hφ,hc,hh,hU,τ,hτ,ho,hb⟩

end Septic.Price

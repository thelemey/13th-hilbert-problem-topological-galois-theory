import Septic.PriceFiveCases
import Septic.PriceNoAltSix

/-! Записка 58. §§7–8. Остаются только S₆, A₇ и S₇. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {G : Type} [Group G] [Finite G] [Algebra k P]
    {j : P →ₐ[k] Ω} {ρ : G →* (P ≃ₐ[k] P)}
variable {n : ℕ} {x : Fin n → P} {f : GroupAt j E →* G}

open Equiv

inductive ThreeCases (H : Type) [Group H] (m : ℕ) : Prop where
  | symSix (e : H ≃* Perm (Fin 6)) (hm : m = 12)
  | altSeven (e : H ≃* A7) (hd : 6 ∣ m) (hm : m < 60)
  | symSeven (e : H ≃* Perm Label) (hd : 12 ∣ m) (hm : m < 120)

theorem three_cases [Algebra k M] [IsAlgClosed k] [CharZero k] [CharZero M]
    {m : ℕ} {σ : G →* Perm Label} (hi : Function.Injective σ)
    (h : CurveField k M) {τ : G →* (M ≃ₐ[k] M)} (hu : Function.Injective τ)
    (hb : Bundle τ m) (hr : FiveCases G m) : ThreeCases G m := by
  cases hr with
  | pair e hm => exact (no_pair e h hu (twelve hi) (hm ▸ hb)).elim
  | altSix e hm => exact (no_alt_six e h hu (twelve hi) (hm ▸ hb)).elim
  | symSix e hm => exact .symSix e hm
  | altSeven e hd hm => exact .altSeven e hd hm
  | symSeven e hd hm => exact .symSeven e hd hm

set_option maxHeartbeats 800000 in
theorem three_failure [IsAlgClosed k] [CharZero k] [CharZero Ω]
    {r c : ℕ} (hr : (r = 6 ∧ c = 30) ∨ (r = 7 ∧ c = 42))
    {σ : G →* Equiv.Perm (Fin r)} (hσ : Function.Injective σ)
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hd : FullDescent ρ j he 1) (hbad : c * extensionDegree (base ρ j) E < Nat.card G) :
    0 < sheets j E ∧ c * sheets j E < Nat.card (GroupAt j E) ∧
    ThreeCases (GroupAt j E) (sheets j E) ∧
    ∃ (φ : GroupAt j E →* G) (U : IntermediateField k (joinField j E)),
      Function.Injective φ ∧ Compatible ρ φ ∧ PriceFormula ρ j E φ.range ∧ Component E U ∧
      ∃ τ : GroupAt j E →* (U ≃ₐ[k] U), Function.Injective τ ∧
        Over (downstairs (M:=joinField j E) (B:=E) k) τ ∧ Bundle τ (sheets j E) := by
  obtain ⟨hs,hw,hr',φ,U,hφ,hc,hh,hU,τ,hτ,ho,hb⟩ :=
    large_failure hr hσ hi ht hu hl he hp hd hbad
  letI : Finite (GroupAt j E) := Finite.of_injective φ hφ
  obtain ⟨π,hπ⟩ := on_seven hr (σ:=σ.comp φ) (hσ.comp hφ)
  exact ⟨hs,hw,three_cases hπ hU.curve hτ hb hr',φ,U,hφ,hc,hh,hU,τ,hτ,ho,hb⟩

end Septic.Price

import Septic.PriceFiveCases
import Septic.PriceProfile

/-! Записка 58. §4. Нижняя оценка для всех групп порядка 168 на семи буквах и всех линейных источников. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {G : Type} [Group G] [Finite G] [Algebra k P]
    {j : P →ₐ[k] Ω} {ρ : G →* (P ≃ₐ[k] P)}
variable {n : ℕ} {x : Fin n → P} {f : GroupAt j E →* G}

open Equiv

omit [Finite G] in
theorem FiveCases.size {m : ℕ} (h : FiveCases G m) :
    Nat.card G = 240 ∨ Nat.card G = 360 ∨ Nat.card G = 720 ∨
    Nat.card G = 2520 ∨ Nat.card G = 5040 := by
  cases h with
  | pair e hm =>
    rw [Nat.card_congr e.toEquiv,Nat.card_prod,Nat.card_perm,Nat.card_perm,Nat.card_fin,Nat.card_fin]
    decide
  | altSix e hm =>
    rw [Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin]
    decide
  | symSix e hm =>
    rw [Nat.card_congr e.toEquiv,Nat.card_perm,Nat.card_fin]
    decide
  | altSeven e hd hm =>
    rw [Nat.card_congr e.toEquiv,A7,nat_card_alternatingGroup,Nat.card_fin]
    decide
  | symSeven e hd hm =>
    rw [Nat.card_congr e.toEquiv,Nat.card_perm,Nat.card_fin]
    decide

theorem small_lower [IsAlgClosed k] [CharZero k] [CharZero Ω]
    {σ : G →* Perm Label} (hσ : Function.Injective σ) (hc : Nat.card G < 240)
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hd : FullDescent ρ j he 1) :
    Nat.card G ≤ 42 * extensionDegree (base ρ j) E := by
  by_contra! h
  obtain ⟨_,_,hh,φ,_,hφ,_⟩ :=
    large_failure (Or.inr ⟨rfl,rfl⟩) hσ hi ht hu hl he hp hd h
  have := Nat.card_le_card_of_injective φ hφ
  have := hh.size
  omega

theorem plane_lower [IsAlgClosed k] [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
    {σ : G →* Perm Label} (hσ : Function.Injective σ) (hc : Nat.card G = 168)
    (j : P →ₐ[k] Ω) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x) :
    4 ≤ price ρ j 1 := by
  obtain ⟨⟨hp,E,he,he',hd⟩,_⟩ := price_upper j hu hσ (le_refl 1) (by decide)
  rw [← he'] at hp ⊢
  have := small_lower hσ (by omega) hi ht hu hl he hp hd.forget
  omega

end Septic.Price

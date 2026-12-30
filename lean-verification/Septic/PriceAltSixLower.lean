import Septic.PriceThreeCases
import Septic.PriceProfile

/-! Записка 58. §1. Нижняя граница двенадцать для знакопеременной группы шести букв. -/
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
theorem ThreeCases.size {m : ℕ} (h : ThreeCases G m) :
    Nat.card G = 720 ∨ Nat.card G = 2520 ∨ Nat.card G = 5040 := by
  cases h with
  | symSix e hm =>
    rw [Nat.card_congr e.toEquiv,Nat.card_perm,Nat.card_fin]
    decide
  | altSeven e hd hm =>
    rw [Nat.card_congr e.toEquiv,A7,nat_card_alternatingGroup,Nat.card_fin]
    decide
  | symSeven e hd hm =>
    rw [Nat.card_congr e.toEquiv,Nat.card_perm,Nat.card_fin]
    decide

theorem proper_lower [IsAlgClosed k] [CharZero k] [CharZero Ω]
    {r c : ℕ} (hr : (r = 6 ∧ c = 30) ∨ (r = 7 ∧ c = 42))
    {σ : G →* Perm (Fin r)} (hσ : Function.Injective σ) (hc : Nat.card G < 720)
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hd : FullDescent ρ j he 1) :
    Nat.card G ≤ c * extensionDegree (base ρ j) E := by
  by_contra! h
  obtain ⟨_,_,hh,φ,_,hφ,_⟩ :=
    three_failure hr hσ hi ht hu hl he hp hd h
  have := Nat.card_le_card_of_injective φ hφ
  have := hh.size
  omega

theorem alt_six_lower [IsAlgClosed k] [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
    {σ : alternatingGroup (Fin 6) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] Ω) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective σ) (hl : LinearAction σ x) :
    12 ≤ price σ j 1 := by
  let A := alternatingGroup (Fin 6)
  have hc : Nat.card A = 360 := by rw [nat_card_alternatingGroup,Nat.card_fin];decide
  obtain ⟨⟨hp,E,he,he',hd⟩,_⟩ := price_upper j hu A.subtype_injective (le_refl 1) (by decide)
  rw [← he'] at hp ⊢
  have hh := proper_lower (Or.inl ⟨rfl,rfl⟩) A.subtype_injective (by omega)
    hi ht hu hl he hp hd.forget
  rw [hc] at hh
  omega

end Septic.Price

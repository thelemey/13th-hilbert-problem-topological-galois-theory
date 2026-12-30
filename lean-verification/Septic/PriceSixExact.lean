import Septic.PriceLastCases
import Septic.PriceProfile

/-! Записка 58. §1. Точное значение d₁(S₆) и оценка (3) для всех подгрупп порядка меньше 2520. -/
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
theorem LastCases.size {m : ℕ} (h : LastCases G m) :
    Nat.card G = 2520 ∨ Nat.card G = 5040 := by
  cases h with
  | altSeven e hd hm =>
    rw [Nat.card_congr e.toEquiv,A7,nat_card_alternatingGroup,Nat.card_fin]
    decide
  | symSeven e hd hm =>
    rw [Nat.card_congr e.toEquiv,Nat.card_perm,Nat.card_fin]
    decide

theorem below_alt_seven [IsAlgClosed k] [CharZero k] [CharZero Ω]
    {r c : ℕ} (hr : (r = 6 ∧ c = 30) ∨ (r = 7 ∧ c = 42))
    {σ : G →* Perm (Fin r)} (hσ : Function.Injective σ) (hc : Nat.card G < 2520)
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hd : FullDescent ρ j he 1) :
    Nat.card G ≤ c * extensionDegree (base ρ j) E := by
  by_contra! h
  obtain ⟨_,_,hh,φ,_,hφ,_⟩ :=
    last_failure hr hσ hi ht hu hl he hp hd h
  have := Nat.card_le_card_of_injective φ hφ
  have := hh.size
  omega


theorem six_lower [IsAlgClosed k] [CharZero k] [CharZero Ω]
    {σ : G →* Perm (Fin 6)} (hσ : Function.Injective σ)
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hd : FullDescent ρ j he 1) :
    Nat.card G ≤ 30 * extensionDegree (base ρ j) E := by
  have hh := Nat.card_le_card_of_injective σ hσ
  rw [Nat.card_perm,Nat.card_fin] at hh
  exact below_alt_seven (Or.inl ⟨rfl,rfl⟩) hσ (hh.trans_lt (by decide)) hi ht hu hl he hp hd

theorem six_exact [IsAlgClosed k] [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
    {σ : Perm (Fin 6) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] Ω) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective σ) (hl : LinearAction σ x) :
    price σ j 1 = 24 := by
  obtain ⟨⟨hp,E,he,he',hd⟩,_,hb⟩ := symmetric_bounds j (by decide) hi ht hu hl
  change price σ j 1 ≤ 24 at hb
  rw [← he'] at hp hb ⊢
  have hh := six_lower (σ:=MonoidHom.id (Perm (Fin 6))) Function.injective_id
    hi ht hu hl he hp hd.forget
  rw [Nat.card_perm,Nat.card_fin] at hh
  change 720 ≤ _ at hh
  omega

end Septic.Price

import Septic.PriceSixExact
import Septic.PriceNoSeven

/-! Записка 58. §1. Оценка (3) для всех подгрупп S₇ и точный минимум S₇. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {G : Type} [Group G] [Finite G] [Algebra k P]
    {j : P →ₐ[k] Ω} {ρ : G →* (P ≃ₐ[k] P)}
variable {n : ℕ} {x : Fin n → P} {f : GroupAt j E →* G}

open Equiv

theorem seven_lower [IsAlgClosed k] [CharZero k] [CharZero Ω]
    {σ : G →* Perm (Fin 7)} (hσ : Function.Injective σ)
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hd : FullDescent ρ j he 1) :
    Nat.card G ≤ 42 * extensionDegree (base ρ j) E := by
  by_contra! h
  obtain ⟨hs,_,hc,φ,U,hφ,_,_,hU,τ,hτ,_,hb⟩ :=
    last_failure (Or.inr ⟨rfl,rfl⟩) hσ hi ht hu hl he hp hd h
  letI : Finite (GroupAt j E) := Finite.of_injective φ hφ
  cases hc with
  | altSeven e _ hm => exact no_alt_seven e hU.curve hτ hs hm hb
  | symSeven e _ hm => exact no_sym_seven e hU.curve hτ hs hm hb

theorem seven_exact [IsAlgClosed k] [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
    {σ : Perm (Fin 7) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] Ω) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective σ) (hl : LinearAction σ x) :
    price σ j 1 = 120 := by
  obtain ⟨⟨hp,E,he,he',hd⟩,_,hb⟩ := symmetric_bounds j (by decide) hi ht hu hl
  change price σ j 1 ≤ 120 at hb
  rw [← he'] at hp hb ⊢
  have hh := seven_lower (σ:=MonoidHom.id (Perm (Fin 7))) Function.injective_id
    hi ht hu hl he hp hd.forget
  rw [Nat.card_perm,Nat.card_fin] at hh
  change 5040 ≤ _ at hh
  omega

theorem alt_seven_lower [IsAlgClosed k] [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
    {σ : alternatingGroup (Fin 7) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] Ω) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective σ) (hl : LinearAction σ x) :
    60 ≤ price σ j 1 := by
  let A := alternatingGroup (Fin 7)
  have hc : Nat.card A = 2520 := by rw [nat_card_alternatingGroup,Nat.card_fin];decide
  obtain ⟨⟨hp,E,he,he',hd⟩,_⟩ := price_upper j hu A.subtype_injective (le_refl 1) (by decide)
  rw [← he'] at hp ⊢
  have hh := seven_lower A.subtype_injective
    hi ht hu hl he hp hd.forget
  rw [hc] at hh
  omega

end Septic.Price

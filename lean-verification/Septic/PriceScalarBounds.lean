import Septic.PriceScalarCost
import Septic.PriceSevenExact

/-! Записка 58. §4. Границы для Sₙ и оба точных значения в характеристике нуль. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
namespace Scalar
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F E D : IntermediateField k M}
variable {P G : Type} [Field P] [Algebra k P] [Group G] {j : P →ₐ[k] M}
    {ρ : G →* (P ≃ₐ[k] P)} {n d : ℕ} {x : Fin n → P} {C : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000
variable [Finite G] [CharZero M] [IsAlgClosed M] {l : ℕ}

open Equiv
open scoped Nat
variable [CharZero k]

theorem six_bound {p : G →* Perm (Fin 6)} (hp : Function.Injective p)
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x) (hm : l ∈ costs ρ j 1) :
    Nat.card G ≤ 30 * l := by
  letI := closed_constants k M
  obtain ⟨σ,_,hu',hi',ht',hl',q,⟨hq,E,he,he',hd⟩,hb⟩ := transfer hi ht hu hl hm
  rw [← he'] at hq hb
  exact (six_lower hp hi' ht' hu' hl' he hq hd.forget).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hm.1 hb))

theorem seven_bound {p : G →* Perm (Fin 7)} (hp : Function.Injective p)
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x) (hm : l ∈ costs ρ j 1) :
    Nat.card G ≤ 42 * l := by
  letI := closed_constants k M
  obtain ⟨σ,_,hu',hi',ht',hl',q,⟨hq,E,he,he',hd⟩,hb⟩ := transfer hi ht hu hl hm
  rw [← he'] at hq hb
  exact (seven_lower hp hi' ht' hu' hl' he hq hd.forget).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hm.1 hb))

theorem symmetric_bounds {s : ℕ} {v : Fin s → P}
    {σ : Equiv.Perm (Fin n) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] M) (hn : 3 ≤ n) (hi : AlgebraicIndependent k v)
    (ht : generated k v = ⊤) (hu : Function.Injective σ) (hl : LinearAction σ v) :
    price σ j 1 ∈ costs σ j 1 ∧
    n.factorial / (Finset.Icc 1 n).lcm id ∣ price σ j 1 ∧ price σ j 1 ≤ (n-2)! := by
  have ha : Function.Injective (MonoidHom.id (Equiv.Perm (Fin n))) := Function.injective_id
  obtain ⟨hm,hb⟩ := price_upper j hu ha (le_refl 1) (by omega)
  have he := divisor hi ht hu hl hm
  rw [symmetric_exponent,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at he
  exact ⟨hm,he,by simpa only [Nat.sub_sub] using hb⟩

theorem six_exact
    {σ : Perm (Fin 6) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] M) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective σ) (hl : LinearAction σ x) :
    price σ j 1 = 24 := by
  obtain ⟨hm,_,hb⟩ := symmetric_bounds j (by decide) hi ht hu hl
  change price σ j 1 ≤ 24 at hb
  have hh := six_bound (p:=MonoidHom.id (Perm (Fin 6))) Function.injective_id
    hi ht hu hl hm
  rw [Nat.card_perm,Nat.card_fin] at hh
  change 720 ≤ _ at hh
  omega

theorem seven_exact
    {σ : Perm (Fin 7) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] M) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective σ) (hl : LinearAction σ x) :
    price σ j 1 = 120 := by
  obtain ⟨hm,_,hb⟩ := symmetric_bounds j (by decide) hi ht hu hl
  change price σ j 1 ≤ 120 at hb
  have hh := seven_bound (p:=MonoidHom.id (Perm (Fin 7))) Function.injective_id
    hi ht hu hl hm
  rw [Nat.card_perm,Nat.card_fin] at hh
  change 5040 ≤ _ at hh
  omega

end Scalar

end Septic.Price

import Septic.PriceTorsorUpper
import Septic.PriceSymmetricCost

/-! Записка 58. §1. Обе общие границы для минимума с сохранением регулярного действия. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct Nat
variable {k M P G : Type} [Field k] [Field M] [Field P]
    [Algebra k M] [Algebra k P] [Group G] [Finite G]
    {E : IntermediateField k M} {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M}
    {d n : ℕ} {α : G →* Equiv.Perm (Fin n)} {x : Fin n → P} {y : Fin n → M}

def costs (ρ : G →* (P ≃ₐ[k] P)) (j : P →ₐ[k] M) (d : ℕ) : Set ℕ :=
  {l | 0 < l ∧ ∃ (E : IntermediateField k M) (he : base ρ j ≤ E),
    extensionDegree (base ρ j) E = l ∧ Descended ρ j he d}

noncomputable def price (ρ : G →* (P ≃ₐ[k] P)) (j : P →ₐ[k] M) (d : ℕ) :=
  sInf (costs ρ j d)

variable [CharZero k] [CharZero M]

theorem cost_divisor [IsAlgClosed k] {v : Fin n → P} (hi : AlgebraicIndependent k v)
    (ht : generated k v = ⊤) (hu : Function.Injective ρ) (hl : LinearAction ρ v)
    {l : ℕ} (hm : l ∈ costs ρ j 1) : Nat.card G / Monoid.exponent G ∣ l := by
  obtain ⟨hp,E,he,rfl,hd⟩ := hm
  exact general_divisor hi ht hu hl he hp hd.forget

variable [IsAlgClosed M]

theorem price_upper (j : P →ₐ[k] M) (hu : Function.Injective ρ)
    (hi : Function.Injective α) (hd : 1 ≤ d) (hn : d ≤ n-2) :
    price ρ j d ∈ costs ρ j d ∧ price ρ j d ≤ (n-d-1)! := by
  obtain ⟨E,he,hp,hb,hc⟩ := torsor_upper j hu hi hd hn
  have hm : extensionDegree (base ρ j) E ∈ costs ρ j d := ⟨hp,E,he,rfl,hc⟩
  exact ⟨Nat.sInf_mem ⟨_,hm⟩,(Nat.sInf_le hm).trans hb⟩

theorem symmetric_bounds [IsAlgClosed k] {s : ℕ} {v : Fin s → P}
    {σ : Equiv.Perm (Fin n) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] M) (hn : 3 ≤ n) (hi : AlgebraicIndependent k v)
    (ht : generated k v = ⊤) (hu : Function.Injective σ) (hl : LinearAction σ v) :
    price σ j 1 ∈ costs σ j 1 ∧
    n.factorial / (Finset.Icc 1 n).lcm id ∣ price σ j 1 ∧ price σ j 1 ≤ (n-2)! := by
  have ha : Function.Injective (MonoidHom.id (Equiv.Perm (Fin n))) := Function.injective_id
  obtain ⟨hm,hb⟩ := price_upper j hu ha (le_refl 1) (by omega)
  have he := cost_divisor hi ht hu hl hm
  rw [symmetric_exponent,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at he
  exact ⟨hm,he,by simpa only [Nat.sub_sub] using hb⟩

end Septic.Price

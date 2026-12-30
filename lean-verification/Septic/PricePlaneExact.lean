import Septic.PricePlaneBounds
import Septic.PriceSevenExact
import Septic.PriceAltSixLower

/-! Записка 58. §§3–4. Три оставшихся равенства из таблицы §1. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField Equiv
namespace Plane
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed M] [Group G] [Finite G]
    {ρ : G →* (P ≃ₐ[k] P)} {n : ℕ} {x : Fin n → P}

theorem binary_exact {σ : Binary.J →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] M) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective σ) (hl : LinearAction σ x) :
    price σ j 1 = 4 := by
  apply le_antisymm _ (Binary.lower j hi ht hu hl)
  have he : Function.Injective (MonoidHom.id Binary.J) := Function.injective_id
  have hp := quartic_upper j hu he
  have hc := index_from_order he
  rw [Binary.size] at hc
  omega

theorem alt_six_exact {σ : alternatingGroup (Fin 6) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] M) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective σ) (hl : LinearAction σ x) :
    price σ j 1 = 12 := by
  apply le_antisymm _ (alt_six_lower j hi ht hu hl)
  obtain ⟨f,hf,he⟩ := icosa_index
  have hp := conic_upper j hu hf
  rwa [he] at hp

theorem alt_seven_exact {σ : alternatingGroup (Fin 7) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] M) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective σ) (hl : LinearAction σ x) :
    price σ j 1 = 60 := by
  apply le_antisymm _ (alt_seven_lower j hi ht hu hl)
  obtain ⟨f,hf,he⟩ := fano_index
  have hp := quartic_upper j hu hf
  rwa [he] at hp

end Plane

end Septic.Price

import Septic.PriceScalarDescent

/-! Записка 58. §4. Перенос любой допустимой степени к алгебраически замкнутым константам. -/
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

theorem transfer (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x) (hm : l ∈ costs ρ j d) :
    let K := algebraicClosure k M
    ∃ σ : NewAction G j K, Extends ρ σ ∧ Function.Injective σ ∧
      AlgebraicIndependent K (intoJoin j K ∘ x) ∧ generated K (intoJoin j K ∘ x) = ⊤ ∧
      LinearAction σ (intoJoin j K ∘ x) ∧
      ∃ q ∈ costs σ (joinField j K).val d, q ∣ l := by
  intro K
  obtain ⟨hp,E,he,rfl,hd⟩ := hm
  obtain ⟨σ,hσ⟩ := action j K hi ht ρ
  refine ⟨σ,hσ,hσ.faithful hu,coordinates_free hi j,coordinates_top ht j K,hσ.linear hl,?_⟩
  have he' : base σ (joinField j K).val ≤ scalar K E := by
    rw [hσ.fixed hu]
    exact scalar_mono K he
  obtain ⟨hq,hb⟩ := scalar_dvd he hp
  refine ⟨extensionDegree (scalar K (base ρ j)) (scalar K E),
    ⟨hq,scalar K E,he',?_,hσ.descended hu le_rfl hd he'⟩,hb⟩
  rw [hσ.fixed hu]

theorem closed_constants (k M : Type) [Field k] [Field M] [Algebra k M] [IsAlgClosed M] :
    IsAlgClosed (algebraicClosure k M) :=
  (IsAlgClosed.algebraicClosure_eq_bot_iff _ M).mp (algebraicClosure.algebraicClosure_eq_bot k M)

theorem divisor [CharZero k] (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x) (hm : l ∈ costs ρ j 1) :
    Nat.card G / Monoid.exponent G ∣ l := by
  letI := closed_constants k M
  obtain ⟨σ,_,hu',hi',ht',hl',q,hq,hb⟩ := transfer hi ht hu hl hm
  exact dvd_trans (cost_divisor hi' ht' hu' hl' hq) hb

end Scalar

end Septic.Price

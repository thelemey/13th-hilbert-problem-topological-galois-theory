import Septic.NinetyUpperArithmetic

/-! Записка 52. §8. Точная степень промежуточного поля и короткие списки для пары и нормировки. -/
namespace Septic.Ninety
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E D F₀ F₁ : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L))

include ρ in
theorem field_numbers (he : K ≤ E) (hm : E ⊓ L.restrictScalars k = K)
    (hn : extensionDegree K E = 90) (h : FieldChain L D F₁ F₀)
    (hd : E ⊔ L.restrictScalars k = L.restrictScalars k ⊔ D)
    (hp : 0 < extensionDegree K F₁) :
    extensionDegree K (F₁ ⊓ (L.restrictScalars k ⊔ D)) = 90 ∧
    ∃ n r : ℕ, n ∈ Finset.Icc 1 3 ∧ r ∣ 8 ∧
      extensionDegree K F₁ = 90 * n ∧ extensionDegree K F₀ = 90 * n * r := by
  let T := F₁ ⊓ (L.restrictScalars k ⊔ D)
  have hk : K ≤ T := le_sup_left.trans h.middle
  have hi := smaller_inter h.full hk (show T ≤ F₁ from inf_le_left)
  have ht : extensionDegree K T = 90 := by
    rw [degree_over_L ρ hk hi,show T ⊔ L.restrictScalars k = _ from h.composite_eq,
      ← hd,← degree_over_L ρ he hm,hn]
  have hc := degree_mul hk (show T ≤ F₁ from inf_le_left)
  rw [ht] at hc
  refine ⟨ht,extensionDegree T F₁,extensionDegree F₁ F₀,
    Finset.mem_Icc.mpr ⟨?_,h.cubic⟩,h.eight,hc.symm,?_⟩
  · omega
  rw [hc,degree_mul h.base h.last]

end Septic.Ninety

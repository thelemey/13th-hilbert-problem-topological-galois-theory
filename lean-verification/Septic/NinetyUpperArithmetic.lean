import Septic.NormalChain

/-! Записка 52. Степени полей данных из записки 50 через степень произвольной полной ступени, содержащей правую кривую. -/
namespace Septic.Ninety
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E D F₀ F₁ : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L))

include ρ in
theorem degree_over_L (he : K ≤ E) (hm : E ⊓ L.restrictScalars k = K) :
    extensionDegree K E = extensionDegree (L.restrictScalars k) (E ⊔ L.restrictScalars k) := by
  have hh := full_degree ρ (le_rfl : K ≤ K) (inf_eq_left.mpr (base_le L))
  rw [sup_eq_right.mpr (base_le L)] at hh
  exact degree_cancel (base_le L) le_sup_right he le_sup_left hh (full_degree ρ he hm) Nat.card_pos

include ρ in
theorem middle_dvd (he : K ≤ E) (hm : E ⊓ L.restrictScalars k = K)
    (h : FieldChain L D F₁ F₀) (hd : D ≤ E ⊔ L.restrictScalars k) :
    extensionDegree K (F₁ ⊓ (L.restrictScalars k ⊔ D)) ∣ extensionDegree K E := by
  have hk : K ≤ F₁ ⊓ (L.restrictScalars k ⊔ D) := le_sup_left.trans h.middle
  have hi := smaller_inter h.full hk inf_le_left
  rw [degree_over_L ρ hk hi,degree_over_L ρ he hm,h.composite_eq]
  exact ⟨_,(degree_mul (show L.restrictScalars k ≤ L.restrictScalars k ⊔ D from le_sup_left)
    (sup_le le_sup_right hd)).symm⟩

include ρ in
theorem upper_bounds (he : K ≤ E) (hm : E ⊓ L.restrictScalars k = K)
    (hn : extensionDegree K E = 90) (h : FieldChain L D F₁ F₀)
    (hd : D ≤ E ⊔ L.restrictScalars k) :
    extensionDegree K F₁ ≤ 270 ∧ extensionDegree K F₀ ≤ 2160 := by
  have hdv := middle_dvd ρ he hm h hd
  rw [hn] at hdv
  have hk : K ≤ F₁ ⊓ (L.restrictScalars k ⊔ D) := le_sup_left.trans h.middle
  have hj : extensionDegree K F₁ ≤ 270 := by
    rw [← degree_mul hk inf_le_left]
    exact Nat.mul_le_mul (Nat.le_of_dvd (by decide) hdv) h.cubic
  refine ⟨hj,?_⟩
  rw [← degree_mul h.base h.last]
  exact Nat.mul_le_mul hj (Nat.le_of_dvd (by decide) h.eight)

end Septic.Ninety

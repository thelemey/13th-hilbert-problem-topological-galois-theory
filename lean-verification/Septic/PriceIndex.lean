import Septic.PriceRestriction
import Septic.StageDegrees

/-! Записка 58. §2. Обе формулы (1) для любой выбранной компоненты. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {G : Type} [Group G] [Finite G] [Algebra k P]
    {j : P →ₐ[k] Ω} {ρ : G →* (P ≃ₐ[k] P)}

theorem size_fixed {U : Subgroup (P ≃ₐ[k] P)} [Finite U] :
    extensionDegree (fixedField U) ⊤ = Nat.card U := by
  let C := fixedField U
  have he : (⊤ : IntermediateField C P).restrictScalars k = ⊤ := by ext;exact Iff.rfl
  rw [← he,degree_restrict,IntermediateField.finrank_top']
  exact fixed_size.2

theorem fixed_cost (hu : Function.Injective ρ) (j : P →ₐ[k] Ω) (H : Subgroup G) :
    extensionDegree (base ρ j) ((fixedField (H.map ρ)).map j) = H.index ∧
    extensionDegree ((fixedField (H.map ρ)).map j) j.fieldRange = Nat.card H := by
  letI : Finite (H.map ρ) :=
    Finite.of_surjective (ρ.subgroupMap H) (ρ.subgroupMap_surjective H)
  constructor
  · rw [base,Monodromy.degree_map (field_le ρ H)]
    exact Cost.subgroup_degree hu H
  rw [AlgHom.fieldRange_eq_map,Monodromy.degree_map le_top,size_fixed,
    Subgroup.card_map_of_injective hu]

noncomputable def sheets (j : P →ₐ[k] Ω) (E : IntermediateField k Ω) :=
  extensionDegree j.fieldRange (E ⊔ j.fieldRange)

structure PriceFormula (ρ : G →* (P ≃ₐ[k] P)) (j : P →ₐ[k] Ω)
    (E : IntermediateField k Ω) (H : Subgroup G) : Prop where
  inter : E ⊓ j.fieldRange = (fixedField (H.map ρ)).map j
  degree : extensionDegree (base ρ j) E = H.index * sheets j E
  multiple : sheets j E = extensionDegree (E ⊓ j.fieldRange) E
  order : finrank E (joinField j E) = Nat.card H

set_option maxHeartbeats 650000 in
theorem index_formula (hu : Function.Injective ρ) [FiniteDimensional E (joinField j E)]
    (hg : IsGalois E (joinField j E)) {f : GroupAt j E →* G} (hi : Function.Injective f)
    (hf : Compatible ρ f) : PriceFormula ρ j E f.range := by
  have hh := compatible_intersection hf hg
  have ho : finrank E (joinField j E) = Nat.card f.range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
    exact (IsGalois.card_aut_eq_finrank E (joinField j E)).symm
  obtain ⟨hl,hr⟩ := fixed_cost hu j f.range
  have he : base ρ j ≤ (fixedField (f.range.map ρ)).map j := IntermediateField.map_mono j (field_le ρ f.range)
  rw [← hh] at he hl hr
  have hv : extensionDegree E (E ⊔ j.fieldRange) = Nat.card f.range := by
    rw [degree_sup]
    exact ho
  have hm : extensionDegree (E ⊓ j.fieldRange) E = sheets j E :=
    degree_cancel inf_le_right le_sup_right inf_le_left le_sup_left hr hv Nat.card_pos
  refine ⟨hh,?_,hm.symm,ho⟩
  rw [← degree_mul he inf_le_left,hl,hm]

end Septic.Price

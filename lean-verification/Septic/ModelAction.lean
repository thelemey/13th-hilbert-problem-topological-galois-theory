import Septic.FourInput
import Septic.SquareOrbit

/-! Записка 44, §9. Чётная перестановка исходных корней
сохраняет поле модели и фиксирует все выбранные инварианты. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {p q : Ω} {x : Label → Ω}

theorem parameter_action (σ : Ω ≃ₐ[F] Ω) (e : Equiv.Perm Label)
    (hx : ∀ i, σ (x i) = x (e i)) (hp : σ p = p) (hq : σ q = q) :
    let E := parameterModel (labelField F x) p q
    ∃ μ : E ≃ₐ[F] E, ∀ a : E, (μ a : Ω) = σ a := by
  intro E
  unfold E
  rw [parameterModel_eq]
  apply stable_adjoin σ
  have he : σ ∘ x = x ∘ e := funext hx
  rw [Set.image_union,← Set.range_comp,he,Set.range_comp,Set.range_eq_univ.mpr e.surjective,
    Set.image_univ,Set.image_insert_eq,Set.image_singleton,hp,hq]

theorem critical_permutation (σ : Ω ≃ₐ[F] Ω) (e : Equiv.Perm Label)
    (hx : ∀ i, σ (x i) = x (e i)) (hp : σ p = p) (hq : σ q = q) (i : Label) :
    σ (criticalImage p q x i) = criticalImage p q x (e i) := by
  simp only [criticalImage,moving,map_pow,map_div₀,map_sub,hx,hp,hq]

theorem critical_mem (F : Type) [Field F] [Algebra F Ω] (x : Label → Ω) (p q : Ω) :
    crossField F (criticalImage p q x) ≤ parameterModel (labelField F x) p q := by
  let A := labelField F x
  let E := parameterModel A p q
  have hp : p ∈ E := subset_adjoin A _ (by simp)
  have hq : q ∈ E := subset_adjoin A _ (by simp)
  apply (crossField_le F _).trans
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  have hm : x i ∈ E := parameterModel_mem (subset_adjoin F _ (Set.mem_range_self i))
  exact pow_mem (E.div_mem (sub_mem hm hp) (sub_mem hm hq)) 2

end Septic

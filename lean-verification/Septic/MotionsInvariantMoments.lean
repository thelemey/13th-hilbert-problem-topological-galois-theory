import Septic.MotionsFirstMoment
import Septic.MotionsFromCurve

/-! Записка 61. §7. Среднее и все центрированные моменты — элементы поля текущего этапа. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
    {D : IntermediateField k M}
variable {E : Type} [Field E] [Algebra E M] {x : Label → M} {U g : E[X]}

theorem power_sum_base [IsGalois E M] (π : A7 ≃* (M ≃ₐ[E] M))
    (hy : PermutesSeven π y) (n : ℕ) :
    (∑ l, y l ^ n) ∈ Set.range (algebraMap E M) := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  obtain ⟨g,rfl⟩ := π.surjective σ
  simp only [map_sum,map_pow,hy g]
  exact Equiv.sum_comp g.val (fun l => y l ^ n)

theorem mean_base [IsGalois E M] (π : A7 ≃* (M ≃ₐ[E] M)) (hy : PermutesSeven π y) :
    meanSeven y ∈ Set.range (algebraMap E M) := by
  obtain ⟨b,hb⟩ := power_sum_base π hy 1
  simp only [pow_one] at hb
  exact ⟨7⁻¹*b,by rw [map_mul,map_inv₀,map_ofNat,hb,meanSeven]⟩

theorem moments_map {Ω : Type} [Field Ω] [Algebra E Ω] (e : M →ₐ[E] Ω)
    (y : Label → M) (n : ℕ) :
    moment (e ∘ y) n = e (moment y n) := by
  simp only [moment,centerSeven,meanSeven,map_sum,map_pow,map_sub,map_mul,map_inv₀,
    map_ofNat,Function.comp_apply]

theorem ambient_moments {Ω : Type} [Field Ω] [Algebra E Ω] (e : M →ₐ[E] Ω)
    [IsGalois E M] (π : A7 ≃* (M ≃ₐ[E] M)) (hπ : PermutesSeven π x) (P : E[X]) :
    meanSeven (labels (e ∘ x) P) ∈ Set.range (algebraMap E Ω) ∧
    ∀ n : ℕ, moment (labels (e ∘ x) P) n ∈ Set.range (algebraMap E Ω) := by
  have hp : PermutesSeven π (labels x P) := by
    intro g l
    rw [labels,labels,← hπ g l,aeval_algHom_apply]
  rw [labels_map]
  constructor
  · obtain ⟨a,ha⟩ := mean_base π hp
    refine ⟨a,?_⟩
    rw [← e.commutes,ha]
    simp only [meanSeven,map_mul,map_inv₀,map_ofNat,map_sum,Function.comp_apply]
  intro n
  obtain ⟨b,hb⟩ := power_sum_base π (PermutesSeven.center π hp) n
  exact ⟨b,by rw [moments_map,← e.commutes,hb];rfl⟩

end Septic.Motions

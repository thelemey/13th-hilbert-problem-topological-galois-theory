import Septic.QuarticMotionDiscMap

/-! Записка 62. §9. Голоморфность проверяется на образующих аффинного кольца. -/
namespace Septic.QuarticMotion
open Set Function Metric
open scoped Classical Topology
variable {R M : Type} [CommRing R] [Algebra ℂ R] [Field M] [Algebra R M]
    {U : Set (Fin 3 → ℂ)} {c : ℂ} {χ : (Fin 3 → ℂ) → R →ₐ[ℂ] ℂ}

variable {A J : Type} [CommRing A] [Algebra ℂ A] {x : J → A}
    {ψ : (Fin 3 → ℂ) → Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ}

theorem regular_on_generators
    (h : ∀ i, ∀ u ∈ U, DifferentiableAt ℂ
      (fun v => ψ v ⟨x i,Algebra.subset_adjoin (Set.mem_range_self i)⟩) u) :
    RegularOnChart ψ U := by
  rintro ⟨a,ha⟩ u hu
  let B := Algebra.adjoin ℂ (Set.range x)
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact h i u hu
  | algebraMap a =>
    change DifferentiableAt ℂ (fun v => ψ v (algebraMap ℂ B a)) u
    have hc : (fun v => ψ v (algebraMap ℂ B a)) = fun _ => a :=
      funext fun v => (ψ v).commutes a
    rw [hc]
    exact differentiableAt_const _
  | add a b ha hb h₁ h₂ =>
    change DifferentiableAt ℂ (fun v => ψ v (⟨a,ha⟩ + ⟨b,hb⟩)) u
    simp only [map_add]
    exact h₁.add h₂
  | mul a b ha hb h₁ h₂ =>
    change DifferentiableAt ℂ (fun v => ψ v (⟨a,ha⟩ * ⟨b,hb⟩)) u
    simp only [map_mul]
    exact h₁.mul h₂

end Septic.QuarticMotion

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Commutator.Basic

/-! Записка 01, §§5–6. Коммутаторы фиксируют набор радикалов.
Каждый показатель может быть своим. Требуются соответствующие корни
единицы в основном поле. -/
namespace Septic.Arnold
open IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {u : Ω}

def Radical (K : Type) [Field K] [Algebra K Ω] (u : Ω) : Prop :=
  ∃ n : ℕ, 0 < n ∧ u^n ∈ Set.range (algebraMap K Ω) ∧
    ∀ z : Ω, z^n = 1 → z ∈ Set.range (algebraMap K Ω)

theorem square_radical (h : u^2 ∈ Set.range (algebraMap K Ω)) : Radical K u := by
  refine ⟨2,by decide,h,fun z hz => ?_⟩
  rcases sq_eq_one_iff.mp hz with h₁|h₁
  · exact ⟨1,by rw [h₁,map_one]⟩
  exact ⟨-1,by rw [h₁,map_neg,map_one]⟩

theorem Radical.map (hu : Radical K u) (σ : Ω ≃ₐ[K] Ω) : Radical K (σ u) := by
  obtain ⟨n,hn,⟨a,ha⟩,he⟩ := hu
  exact ⟨n,hn,⟨a,by rw [← map_pow,← ha,σ.commutes]⟩,he⟩

theorem Radical.multiple (hu : Radical K u) (σ : Ω ≃ₐ[K] Ω) :
    ∃ c : K, σ u = algebraMap K Ω c * u := by
  by_cases hz : u = 0
  · exact ⟨1,by rw [hz,map_zero,mul_zero]⟩
  obtain ⟨n,_,⟨a,ha⟩,he⟩ := hu
  obtain ⟨c,hc⟩ := he (σ u / u) (by
    rw [div_pow,← map_pow,← ha,σ.commutes,ha,div_self (pow_ne_zero n hz)])
  exact ⟨c,by rw [hc,div_mul_cancel₀ _ hz]⟩

theorem Radical.commute (hu : Radical K u) (σ τ : Ω ≃ₐ[K] Ω) :
    σ (τ u) = τ (σ u) := by
  obtain ⟨a,ha⟩ := hu.multiple σ
  obtain ⟨b,hb⟩ := hu.multiple τ
  rw [hb,ha,map_mul,map_mul,σ.commutes,τ.commutes,ha,hb,mul_left_comm]

theorem Radical.fixed (hu : Radical K u) (σ τ : Ω ≃ₐ[K] Ω) :
    ⁅σ,τ⁆ u = u := by
  change σ (τ (σ⁻¹ (τ⁻¹ u))) = u
  rw [((hu.map τ⁻¹).map σ⁻¹).commute σ τ]
  exact (congrArg τ (σ.apply_symm_apply _)).trans (τ.apply_symm_apply _)

theorem radicals_fixed {S : Set Ω} (h : ∀ u ∈ S, Radical K u) :
    commutator (Ω ≃ₐ[K] Ω) ≤ fixingSubgroup (adjoin K S) := by
  apply Subgroup.commutator_le.mpr
  intro σ _ τ _
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem u hu => exact (h u hu).fixed σ τ
  | algebraMap a => exact (⁅σ,τ⁆ : Ω ≃ₐ[K] Ω).commutes a
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | inv x _ hx => rw [map_inv₀,hx]
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]

end Septic.Arnold

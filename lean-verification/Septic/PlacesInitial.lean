import Septic.TorusResidue
import Septic.ParameterPlace

/-! Записка 59. §5. Сохранение мономиального нормирования при нетривиальном действии на коэффициентах. -/
namespace Septic.Places
open Finset Torus HasseWitt MvPolynomial IntermediateField
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {V : ValuationSubring Ω} {n : ℕ} {x : Fin n → Ω} {t : Ω}

theorem initial_invariant (hc : ConstantUnits M V) (hx : ∀ i, x i ≠ 0)
    (hi : Function.Injective (powerValue V x)) (σ : Ω ≃+* Ω)
    (hs : ∀ a : M, a ≠ 0 → V.valuation (σ (algebraMap M Ω a)) = 1)
    (ht : ∀ i, σ (x i) = x i) (P : MvPolynomial (Fin n) M) :
    V.valuation (σ (aeval x P)) = V.valuation (aeval x P) := by
  by_cases hp : P = 0
  · rw [hp,map_zero,map_zero]
  obtain ⟨a,ha,hm,hu,_⟩ := initial_term hc hx hi hp
  have he (i) (h : i ∈ P.support) :
      V.valuation (σ (term x P i)) = powerValue V x i := by
    unfold term powerValue
    rw [map_mul,map_mul,hs _ (mem_support_iff.mp h),one_mul]
    simp only [map_prod,map_pow,ht]
  have hz : powerValue V x a ≠ 0 := (map_ne_zero _).mpr
    (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i))
  have hs' : aeval x P = ∑ i ∈ P.support, term x P i := eval₂_eq' ..
  rw [hu,hs',map_sum,← he a ha]
  letI : DecidableEq (Fin n →₀ ℕ) := fun a b => Classical.propDecidable (a = b)
  apply V.valuation.map_sum_eq_of_lt ha (by rw [he _ ha];exact hz)
  intro i h
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  rw [he _ h₁,he _ ha]
  exact lt_of_le_of_ne (hm i h₁) (hi.ne fun hh => h₂ (mem_singleton.mpr hh))

theorem generated_invariant (hc : ConstantUnits M V) (hx : ∀ i, x i ≠ 0)
    (hi : Function.Injective (powerValue V x)) (σ : Ω ≃+* Ω)
    (hs : ∀ a : M, a ≠ 0 → V.valuation (σ (algebraMap M Ω a)) = 1)
    (ht : ∀ i, σ (x i) = x i) {y : Ω} (hy : y ∈ generated M x) :
    V.valuation (σ y) = V.valuation y := by
  obtain ⟨P,Q,rfl⟩ := (mem_adjoin_range_iff M x _).mp hy
  rw [map_div₀,map_div₀,map_div₀,initial_invariant hc hx hi σ hs ht,
    initial_invariant hc hx hi σ hs ht]

end Septic.Places

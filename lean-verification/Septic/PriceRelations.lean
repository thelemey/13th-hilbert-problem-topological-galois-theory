import Septic.PriceSeries
import Septic.PriceDenominators

/-! Записка 58. §2. Независимость соотношений, полученных умножением главного уравнения. -/
namespace Septic.Price
open MvPolynomial Finset Module IntermediateField
open scoped Classical
variable {k M ι J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {U : IntermediateField k M} {x : ι → M}
variable {V W : Submodule k U} {p : MvPolynomial ι U} {u : J → U}

theorem series_eval (c : J → MvPolynomial ι k) (u : J → U) (x : ι → M) :
    aeval x (series c u) = ∑ i, aeval x (c i) * (u i).val := by
  simp only [series,map_sum,map_mul,aeval_map_algebraMap,aeval_C]
  rfl

variable {I : Type} [Fintype I] {w : I → U}

theorem separate_relations (hu : FreeAt k x (U.val ∘ u)) (hw : LinearIndependent k w)
    (hp : p ≠ 0) (hz : aeval x p = 0) :
    PolyIndependent k (Sum.elim (fun i => C (u i)) (fun j => C (w j) * p)) := by
  intro c hc
  let a := c ∘ Sum.inl
  let b := c ∘ Sum.inr
  have he : series a u + series b w * p = 0 := by
    rw [Fintype.sum_sum_type] at hc
    simpa only [series,a,b,sum_mul,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
      mul_assoc] using hc
  have ha : ∀ i, a i = 0 := by
    apply hu
    have hh := congrArg (aeval x) he
    rw [map_add,map_mul,hz,mul_zero,add_zero,map_zero,series_eval] at hh
    exact hh
  have h₀ : series a u = 0 := by simp [series,ha]
  rw [h₀,zero_add] at he
  have hb := series_zero hw ((mul_eq_zero.mp he).resolve_right hp)
  exact Sum.rec ha hb

theorem increment_lower [FiniteDimensional k V] [FiniteDimensional k W]
    (hu : FreeAt k x (U.val ∘ u)) (hv : ∀ i, u i ∈ V)
    (hp : p ≠ 0) (hz : aeval x p = 0)
    (hb : ∀ a ∈ W, ∀ t, a * coeff t p ∈ V) :
    Fintype.card J + finrank k W ≤ finrank k V := by
  let b := Module.finBasis k W
  let w := W.subtype ∘ b
  have hw : LinearIndependent k w := b.linearIndependent.map' W.subtype
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have he := separate_relations hu hw hp hz
  rw [← Fintype.card_fin (finrank k W),← Fintype.card_sum]
  apply coefficient_bound he
  rintro (i|i) t
  · rw [Sum.elim_inl,coeff_C]
    split
    · exact hv i
    exact V.zero_mem
  rw [Sum.elim_inr,coeff_C_mul]
  exact hb _ (b i).property _

end Septic.Price

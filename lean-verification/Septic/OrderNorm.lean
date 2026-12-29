import Septic.NormCombination
import Septic.SelectOrder

/-! Записка 49, §7. Порядок нормы равен сумме порядков по всем точкам слоя. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {K : Type} [Field K] [Algebra F K] [Algebra M K] [IsScalarTower F M K]
    {w : Valuation K ℤᵐ⁰} {D : Derivation F K K}
    {T : Finset (Valuation K ℤᵐ⁰)} {y : K} [CharZero M] [CharZero K]
    [IsAlgClosed F] [FiniteDimensional M K]

open Algebra Module

variable (hK : CurveField F K) (hv : CurvePlace F v)
    (hs : ∀ w, w ∈ T ↔ CurvePlace F w ∧ AbovePlace v w)
include hK hv hs

omit [FiniteDimensional M K] [CharZero M] in
theorem CurveField.fiber_select :
    ∃ f : Valuation K ℤᵐ⁰ → K, (∀ w ∈ T, f w ≠ 0) ∧
      ∀ w ∈ T, ∀ z ∈ T, placeOrder w (f z) = if w = z then 1 else 0 := by
  let t := localParameter v
  have ht : Transcendental F (algebraMap M K t) := by
    intro he
    let j := IsScalarTower.toAlgHom F M K
    exact hv.transcendental (x := t) (by rw [show placeOrder v t = 1 from hv.parameter.2];decide)
      ((isAlgebraic_algHom_iff j j.injective).mp he)
  obtain ⟨R,_,hr⟩ := hK.affine_places ht
  have ha (w) (hw : w ∈ T) : CurvePlace F w ∧ AffineAt R w := by
    obtain ⟨hu,hh⟩ := (hs w).mp hw
    exact ⟨hu,hr w hu (hh.1 _ hv.parameter.small.le)⟩
  choose! f hf ho he using fun w hw => hK.select_order (ha w hw).1 (ha w hw).2 ha
  refine ⟨f,hf,fun w hw z hz => ?_⟩
  split
  · subst z; exact ho _ hw
  · exact he _ hz _ hw ‹_›

theorem CurveField.order_norm (ht : ∑ w ∈ T, ramIndex v w = (finrank M K:ℤ)) (y : K) :
    placeOrder v (norm M y) = ∑ w ∈ T, placeOrder w y := by
  by_cases hy : y = 0
  · have hn : norm M y = 0 := not_ne_iff.mp (fun h => Algebra.norm_ne_zero_iff.mp h hy)
    rw [hn,hy]; simp [placeOrder]
  obtain ⟨f,hf,he⟩ := hK.fiber_select hv hs
  have hh (w) (hw : w ∈ T) : 1 ≤ placeOrder v (norm M (f w)) := by
    have hu : w (f w) < 1 := (order_pos _ (hf _ hw)).mp (by rw [he _ hw _ hw,if_pos rfl];decide)
    apply (order_pos v (Algebra.norm_ne_zero_iff.mpr (hf _ hw))).mpr
    apply hK.norm_small hv ((hs w).mp hw).2 _ hu
    intro u h₀ h₁
    by_contra! h₂
    have hl := order_of_pole u h₂
    rw [he u ((hs u).mpr ⟨h₀,h₁⟩) w hw] at hl
    split at hl <;> omega
  have hz := hK.norm_combination hv hs hf he
    ((map_ne_zero_iff _ (algebraMap M K).injective).mpr hv.parameter.1)
  rw [Algebra.norm_algebraMap,order_power,hv.parameter.2,mul_one,← ht] at hz
  have hi (w) (hw : w ∈ T) : 0 < ramIndex v w := ((hs w).mp hw).2.pos hv
  have hj (w) (hw : w ∈ T) : placeOrder v (norm M (f w)) = 1 := by
    by_contra hn
    have hl : ∑ w ∈ T, ramIndex v w <
        ∑ w ∈ T, ramIndex v w * placeOrder v (norm M (f w)) := by
      refine Finset.sum_lt_sum (fun z hz' => le_mul_of_one_le_right (hi z hz').le (hh z hz'))
        ⟨w,hw,?_⟩
      exact lt_mul_of_one_lt_right (hi w hw) (lt_of_le_of_ne (hh w hw) (Ne.symm hn))
    exact hl.ne hz
  rw [hK.norm_combination hv hs hf he hy]
  exact sum_congr rfl fun w hw => by rw [hj w hw,mul_one]

end Septic

import Septic.NormSmall

/-! Записка 49, §7. Порядок нормы как линейная комбинация порядков в слое. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {K : Type} [Field K] [Algebra F K] [Algebra M K] [IsScalarTower F M K]
    {w : Valuation K ℤᵐ⁰} {D : Derivation F K K}
    {T : Finset (Valuation K ℤᵐ⁰)} {y : K} [CharZero M] [CharZero K]
    [IsAlgClosed F] [FiniteDimensional M K]

open Algebra

omit [CharZero M] in
theorem order_product {ι : Type} (S : Finset ι) (f : ι → M) (hf : ∀ i ∈ S, f i ≠ 0) :
    placeOrder v (∏ i ∈ S, f i) = ∑ i ∈ S, placeOrder v (f i) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,order_of_unit _ (map_one _)]
  | insert i s hi ih =>
    have hh (j) (hj : j ∈ s) := hf j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,order_mul _ (hf _ (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hh),ih hh]

variable {f : Valuation K ℤᵐ⁰ → K}

omit [CharZero K] in
theorem order_interpolation (hf : ∀ w ∈ T, f w ≠ 0)
    (he : ∀ w ∈ T, ∀ z ∈ T, placeOrder w (f z) = if w = z then 1 else 0)
    (w : Valuation K ℤᵐ⁰) (hw : w ∈ T) :
    placeOrder w (∏ z ∈ T, f z ^ placeOrder z y) = placeOrder w y := by
  rw [order_product _ _ (fun z hz => zpow_ne_zero _ (hf z hz))]
  calc
    _ = ∑ z ∈ T, placeOrder z y * (if w = z then (1:ℤ) else 0) := by
      exact sum_congr rfl fun z hz => by rw [order_zpow,he w hw z hz]
    _ = _ := by simp [hw]

variable (hK : CurveField F K) (hv : CurvePlace F v)
    (hs : ∀ w, w ∈ T ↔ CurvePlace F w ∧ AbovePlace v w)
include hK hv hs

theorem CurveField.norm_combination (hf : ∀ w ∈ T, f w ≠ 0)
    (he : ∀ w ∈ T, ∀ z ∈ T, placeOrder w (f z) = if w = z then 1 else 0)
    (hy : y ≠ 0) :
    placeOrder v (norm M y) = ∑ w ∈ T, placeOrder w y * placeOrder v (norm M (f w)) := by
  let a := ∏ z ∈ T, f z ^ placeOrder z y
  have ha : a ≠ 0 := prod_ne_zero_iff.mpr (fun z hz => zpow_ne_zero _ (hf z hz))
  have hu : v (norm M (y/a)) = 1 := by
    apply hK.norm_unit hv
    intro w hw hw'
    apply val_one_of_order (div_ne_zero hy ha)
    rw [order_div _ hy ha,show placeOrder w a = _ from
      order_interpolation (y := y) hf he w ((hs w).mpr ⟨hw,hw'⟩),sub_self]
  have ho := order_of_unit v hu
  let N : K →*₀ M := { norm M with
    map_zero' := not_ne_iff.mp (fun h => Algebra.norm_ne_zero_iff.mp h rfl) }
  have hn : norm M (y/a) = norm M y/norm M a := map_div₀ N _ _
  rw [hn,order_div _ (Algebra.norm_ne_zero_iff.mpr hy) (Algebra.norm_ne_zero_iff.mpr ha),sub_eq_zero] at ho
  rw [ho]
  unfold a
  rw [map_prod,order_product _ _ (fun z hz =>
    Algebra.norm_ne_zero_iff.mpr (zpow_ne_zero _ (hf z hz)))]
  apply sum_congr rfl
  intro z _
  have hn' : norm M (f z ^ placeOrder z y) = norm M (f z) ^ placeOrder z y := map_zpow₀ N _ _
  rw [hn',order_zpow]

end Septic

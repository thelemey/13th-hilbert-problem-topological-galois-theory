import Septic.ZeroDivisor

/-! Записки 45–46. Полюса функции совпадают с нулями обратной
функции, а расширение полей не меняется. -/
namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M] {x : M}

theorem inverse_parameter (F : Type) [Field F] [Algebra F M] (x : M) :
    F⟮x⁻¹⟯ = F⟮x⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (F⟮x⟯.inv_mem (mem_adjoin_simple_self F x))
  · apply adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using (F⟮x⁻¹⟯.inv_mem (mem_adjoin_simple_self F x⁻¹))

theorem inverse_transcendental (hx : Transcendental F x) : Transcendental F x⁻¹ :=
  fun h => hx (by simpa only [inv_inv] using h.inv)

theorem inv_order (v : Valuation M ℤᵐ⁰) (x : M) :
    placeOrder v x⁻¹ = -(placeOrder v x) := by
  simpa only [zpow_neg_one,neg_one_mul] using order_zpow v x (-1)

theorem CurvePlace.constant_order {v : Valuation M ℤᵐ⁰} (h : CurvePlace F v) (a : F) :
    placeOrder v (algebraMap F M a) = 0 := by
  have he := order_nonneg _ (h.2 a)
  have hi := order_nonneg _ (h.2 a⁻¹)
  rw [map_inv₀,inv_order] at hi
  omega

theorem pole_divisor [IsAlgClosed F] [CharZero M] (hx : Transcendental F x)
    (hf : FiniteDimensional F⟮x⟯ M) :
    ∃ T : Finset (Valuation M ℤᵐ⁰),
      (∀ v, v ∈ T ↔ CurvePlace F v ∧ placeOrder v x < 0) ∧
      ∑ v ∈ T, placeOrder v x = -(Module.finrank F⟮x⟯ M : ℤ) := by
  have he := inverse_parameter F x
  have hf' : FiniteDimensional F⟮x⁻¹⟯ M :=
    (congrArg (fun K : IntermediateField F M => FiniteDimensional K M) he).mpr hf
  obtain ⟨S,hS,hs⟩ := zero_divisor (inverse_transcendental hx) hf'
  have hx' : x ≠ 0 := by rintro rfl; exact hx isAlgebraic_zero
  have hn := inv_ne_zero hx'
  have hh : Module.finrank F⟮x⁻¹⟯ M = Module.finrank F⟮x⟯ M :=
    congrArg (fun K : IntermediateField F M => Module.finrank K M) he
  refine ⟨S,fun v => ?_,?_⟩
  · rw [hS,← order_pos v hn,inv_order,neg_pos]
  · simp only [inv_order,Finset.sum_neg_distrib,hh] at hs
    omega

end Septic

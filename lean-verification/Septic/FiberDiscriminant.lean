import Septic.TraceRows

/-! Записка 45. Над конечным значением параметра порядок
дискриминанта не меньше кратности места, умноженной на разность
между степенью и числом различных точек слоя. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}
    {u : Fin n → M} {K : IntermediateField F M}

theorem CurveField.fiber_det [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hx : Transcendental F x)
    (hs : ∀ w, w ∈ S ↔ CurvePlace F w ∧ w x < 1)
    (hu : ∀ w ∈ S, ∀ i, w (u i) ≤ 1) (ha : (traceArray F⟮x⟯ u).det ≠ 0)
    (hv : v ∈ S) :
    ((n:ℤ)-S.card)*placeOrder v x ≤ placeOrder v (traceArray F⟮x⟯ u).det := by
  classical
  letI := finite_parameter h.fg h.trdeg hx
  let K := F⟮x⟯
  have hm : x ∈ K := mem_adjoin_simple_self _ _
  obtain ⟨hv',hl⟩ := (hs v).mp hv
  have hn : x ≠ 0 := by rintro rfl; exact hx isAlgebraic_zero
  have he := (order_pos v hn).mpr hl
  choose z hz using fun (w : ↥S) (i : Fin n) =>
    h.residue ((hs w.val).mp w.property).1 (hu w.val w.property i)
  let A : Matrix (↥S) (Fin n) F := Matrix.of z
  obtain ⟨Q,m,hq,hm',hc,hQ⟩ := kernel_rows A.mulVecLin
  rw [Fintype.card_coe] at hc
  obtain ⟨hb,hb'⟩ := det_row_change hv' hq ha
  rw [← hb']
  refine le_trans (b := (m:ℤ)*placeOrder v x)
    (mul_le_mul_of_nonneg_right (by omega) he.le) (det_row_bound hm' hb ?_ ?_ ?_)
  · intro i j
    rw [local_trace_rows]
    apply h.trace_integral hv' hx hm hl
    intro w hw hw'
    have hw'' := (hs w).mpr ⟨hw,hw'⟩
    rw [map_mul]
    exact mul_le_one₀ (row_integral hw (hu w hw'') _) (WithZero.zero_le _) (hu w hw'' j)
  · intro i hi j
    rw [local_trace_rows]
    apply h.trace_small hv' hx hm hl
    intro w hw hw'
    have hw'' := (hs w).mpr ⟨hw,hw'⟩
    let W : ↥S := ⟨w,hw''⟩
    have hh : ∑ l, z W l * Q i l = 0 := congrFun (hQ i hi) W
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (WithZero.zero_le _)
      (row_small hw (z W) (hz W) (Q i) hh) (hu w hw'' j)
  · intro i j
    rw [local_trace_rows]
    exact hv'.rational_order he.ne' (show localTrace K _ ∈ K from
      (Algebra.trace K M _).property)

end Septic

import Septic.TraceFocus
import Septic.DualAway
import Septic.FocusUnit

/-! Записка 49, §7. Критерий регулярности по следам на конечных слоях. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {w : Valuation M ℤᵐ⁰} {R : Subalgebra F M} {S : Finset (Valuation M ℤᵐ⁰)} {z : M}

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem regular_by_order (hd : d ≠ 0) (hw : CurvePlace F w) (ha : a ≠ 0)
    (ho : placeOrder w (d (localParameter w)) ≤ placeOrder w a) :
    w a ≤ w (d (localParameter w)) := by
  have hn := h.uniformizer_ne hw hw.parameter hd
  have hu : w (a/d (localParameter w)) ≤ 1 := by
    by_contra! h'
    have hz := order_of_pole _ h'
    rw [order_div _ ha hn] at hz
    omega
  rw [w.map_div,div_le_one₀ (lt_of_le_of_ne zero_le' (val_ne_zero w hn).symm)] at hu
  exact hu

theorem finite_test (hx : Transcendental F x)
    (ht : ∀ t, Away F v t → Away F v (localTrace F⟮x⟯ (z*t)))
    (hv' : ∀ u, CurvePlace F u → u ≠ v → u x ≤ 1)
    (hw : CurvePlace F w) (hne : w ≠ v) (c : F) (hl : w (algebraMap F M c-x) < 1) :
    w ((algebraMap F M c-x)*z) < 1 := by
  let K := F⟮x⟯
  letI := finite_parameter h.fg h.trdeg hx
  let r := algebraMap F M c-x
  have hr : r ∈ K := K.sub_mem (K.algebraMap_mem _) (mem_adjoin_simple_self _ _)
  obtain ⟨R,_,hR⟩ := h.affine_places hx
  obtain ⟨S,hs,_⟩ := h.layer hx c
  have hi (u) (hu : u ∈ S) : CurvePlace F u ∧ AffineAt R u :=
    ⟨((hs u).mp hu).1,hR u ((hs u).mp hu).1 (hs.integral hu)⟩
  by_contra! hh
  obtain ⟨t,ht',hu,he⟩ := (hR w hw (hv' w hw hne)).focus hw hi hh
  have h₀ := h.trace_focus hw (shift_transcendental hx c) hr hl hu
    (fun u h₁ h₂ h₃ => he u ((hs u).mpr ⟨h₁,h₂⟩) h₃)
  have h₁ : Away F v t := fun u h₂ h₃ => (hR u h₂ (hv' u h₂ h₃)).1 t ht'
  change w (localTrace K (r*z*t)) = 1 at h₀
  rw [mul_assoc,trace_times hr,map_mul,mul_comm] at h₀
  exact (mul_lt_one_of_nonneg_of_lt_one_right (ht t h₁ w hw hne) zero_le' hl).ne h₀

theorem finite_regular (hd : d ≠ 0) (hx : Transcendental F x)
    (ht : ∀ t, Away F v t → Away F v (localTrace F⟮x⟯ (z*t)))
    (hv' : ∀ u, CurvePlace F u → u ≠ v → u x ≤ 1)
    (hw : CurvePlace F w) (hne : w ≠ v) :
    w (z*d x) ≤ w (d (localParameter w)) := by
  by_cases hn : z = 0
  · rw [hn,zero_mul,map_zero]; exact zero_le'
  obtain ⟨c,hc⟩ := h.residue hw (hv' w hw hne)
  let r := algebraMap F M c-x
  have hr : r ≠ 0 := by
    intro he
    exact shift_transcendental hx c (show IsAlgebraic F r from he.symm ▸ isAlgebraic_zero)
  have hs : w r < 1 := by unfold r; rw [w.map_sub_swap]; exact hc
  have ht' := finite_test h hx ht hv' hw hne c hs
  have hu := (order_pos w hr).mpr hs
  have hh := h.derivative_order hw hw.parameter hd hu.ne'
  have he : placeOrder w (d r) = placeOrder w (d x) := by
    rw [show d r = -d x by unfold r; rw [map_sub,d.map_algebraMap,zero_sub],
      placeOrder,w.map_neg,placeOrder]
  have ho := (order_pos w (mul_ne_zero hr hn)).mpr ht'
  rw [order_mul w hr hn] at ho
  apply regular_by_order h hd hw (mul_ne_zero hn (h.derivative_ne hd hx))
  rw [order_mul _ hn (h.derivative_ne hd hx)]
  omega

end Septic

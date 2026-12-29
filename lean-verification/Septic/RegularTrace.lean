import Septic.FunctionGenus
import Septic.PoleTrace
import Septic.RationalOrder

/-! Записка 49, §7. С коэффициентом a связывается форма
a dx / d(x). Для регулярной формы её след по параметру x
регулярен над любым конечным значением. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

def RegularForm (d : Derivation F M M) (a : M) : Prop :=
  ∀ v, CurvePlace F v → v a ≤ v (d (localParameter v))

theorem RegularForm.order (h : RegularForm d a) (hv : CurvePlace F v)
    (ha : a ≠ 0) : placeOrder v (d (localParameter v)) ≤ placeOrder v a := by
  have he := h v hv
  have hu := order_nonneg v (p := a / d (localParameter v)) (by
    rw [v.map_div]
    exact div_le_one_of_le₀ he zero_le')
  have hn : d (localParameter v) ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    exact val_ne_zero v ha (le_antisymm he zero_le')
  rw [order_div v ha hn] at hu
  omega

theorem trace_times {K : IntermediateField F M} (hx : x ∈ K) (a : M) :
    localTrace K (x*a) = x*localTrace K a := by
  let c : K := ⟨x,hx⟩
  have he : x*a = c • a := (Algebra.smul_def c a).symm
  rw [he,localTrace,map_smul,smul_eq_mul,map_mul]
  rfl

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hd : d ≠ 0)
include h hd

theorem RegularForm.layer_small (ha : RegularForm d a) (hv : CurvePlace F v)
    (hx : Transcendental F x) (c : F) (hl : v (algebraMap F M c-x) < 1) :
    v ((algebraMap F M c-x)*(a/d x)) < 1 := by
  let r := algebraMap F M c-x
  have hr : r ≠ 0 := by
    intro hn
    exact shift_transcendental hx c (show IsAlgebraic F r from hn.symm ▸ isAlgebraic_zero)
  by_cases hn : a = 0
  · rw [hn,zero_div,mul_zero,map_zero]; exact zero_lt_one
  have hu := (order_pos v hr).mpr hl
  have hh := h.derivative_order hv hv.parameter hd hu.ne'
  have he : placeOrder v (d r) = placeOrder v (d x) := by
    rw [show d r = -d x by unfold r; rw [map_sub,d.map_algebraMap,zero_sub],
      placeOrder,v.map_neg,placeOrder]
  have hw := h.derivative_ne hd hx
  apply (order_pos v (mul_ne_zero hr (div_ne_zero hn hw))).mp
  rw [order_mul v hr (div_ne_zero hn hw),order_div v hn hw]
  have ho := ha.order hv hn
  omega

theorem RegularForm.trace_finite (ha : RegularForm d a) (hv : CurvePlace F v)
    (hx : Transcendental F x) (hl : v x ≤ 1) :
    v (localTrace F⟮x⟯ (a/d x)) ≤ 1 := by
  let K := F⟮x⟯
  letI := finite_parameter h.fg h.trdeg hx
  obtain ⟨c,hc⟩ := h.residue hv hl
  let r := algebraMap F M c-x
  have hr : r ≠ 0 := by
    intro hn
    exact shift_transcendental hx c (show IsAlgebraic F r from hn.symm ▸ isAlgebraic_zero)
  have ht : r ∈ K := K.sub_mem (K.algebraMap_mem _) (mem_adjoin_simple_self _ _)
  have hs : v r < 1 := by unfold r; rw [v.map_sub_swap]; exact hc
  have hu := h.trace_small hv (shift_transcendental hx c) ht hs
    (a := r*(a/d x)) (fun w hw hw' => ha.layer_small h hd hw hx c hw')
  rw [trace_times ht] at hu
  by_contra! hh
  let b := localTrace K (a/d x)
  have hb : b ≠ 0 := by intro hz; change 1 < v b at hh; rw [hz,map_zero] at hh; exact not_lt_of_ge zero_le_one hh
  have hn := (order_pos v (mul_ne_zero hr hb)).mpr hu
  rw [order_mul v hr hb] at hn
  have hv' := (order_pos v hr).mpr hs
  have hm : b ∈ F⟮r⟯ := by
    unfold r
    rw [shift_parameter]
    exact (Algebra.trace K M _).property
  have hdv := hv.rational_order hv'.ne' hm
  have hneg : placeOrder v b < 0 := order_of_pole v hh
  have hj := Int.le_of_dvd (neg_pos.mpr hneg) (dvd_neg.mpr hdv)
  omega

end Septic

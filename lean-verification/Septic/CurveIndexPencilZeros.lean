import Septic.CurveIndexTrinomial
import Septic.MovingPoles

/-! Записка 04. §4. Полностью разветвлённое значение нуль пучка одной метки. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}

theorem OnPencil.parameter (h : OnPencil j s x) (hj : 0 < j) : s ∈ k⟮x⟯ := by
  let D := k⟮x⟯
  have hx : x ∈ D := mem_adjoin_simple_self k x
  rw [h.solve hj]
  exact D.div_mem (D.toSubalgebra.pow_mem hx _) (D.toSubalgebra.pow_mem (D.add_mem hx D.one_mem) _)

theorem OnPencil.transcendental (h : OnPencil j s x) (hj : 0 < j)
    (hs : Transcendental k s) : Transcendental k x := by
  intro ha
  haveI : Algebra.IsAlgebraic k k⟮x⟯ := isAlgebraic_adjoin_simple ha.isIntegral
  let z : k⟮x⟯ := ⟨s,h.parameter hj⟩
  exact hs ((Algebra.IsAlgebraic.isAlgebraic (R:=k) z).algHom k⟮x⟯.val)

theorem OnPencil.zero_order (h : OnPencil j s x) (hx : v x < 1) :
    placeOrder v s = 7 * placeOrder v x := by
  have hh : v (x+1) = 1 := by
    rw [v.map_add_eq_of_lt_right (hx.trans_eq (map_one v).symm),map_one]
  have hu : v (x^7) = v s := by
    rw [show x^7 = s*(x+1)^j from h,map_mul,map_pow,hh,one_pow,mul_one]
  have he : placeOrder v s = placeOrder v (x^7) := by unfold placeOrder;rw [hu]
  rw [he,order_power]
  norm_num

theorem OnPencil.degree_bound [IsAlgClosed k] [CharZero M] (h : OnPencil j s x)
    (hj : 0 < j) (hc : CurveField k M) (hs : Transcendental k s) :
    7 * finrank k⟮x⟯ M ≤ finrank k⟮s⟯ M := by
  have hx := h.transcendental hj hs
  obtain ⟨S,hS,hd⟩ := zero_divisor hs (finite_parameter hc.fg hc.trdeg hs)
  obtain ⟨T,hT,he⟩ := zero_divisor hx (finite_parameter hc.fg hc.trdeg hx)
  have hn : s ≠ 0 := fun hh => hs (hh.symm ▸ isAlgebraic_zero)
  have hl : T ⊆ S := by
    intro w hw
    obtain ⟨hv,hu⟩ := (hT w).mp hw
    apply (hS w).mpr
    refine ⟨hv,(order_pos _ hn).mp ?_⟩
    rw [h.zero_order hu]
    exact mul_pos (by decide) ((order_pos _ (h.nonzero hn)).mpr hu)
  have hi := sum_le_sum_of_subset_of_nonneg (f:=fun v => placeOrder v s) hl
    (fun v hv _ => ((order_pos _ hn).mpr ((hS v).mp hv).2).le)
  rw [sum_congr rfl (fun v hv => h.zero_order ((hT v).mp hv).2),← mul_sum,he,hd] at hi
  exact_mod_cast hi

end Septic.CurveIndex

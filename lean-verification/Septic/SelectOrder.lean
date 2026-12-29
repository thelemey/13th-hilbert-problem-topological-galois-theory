import Septic.FormCount
import Septic.FocusUnit

/-! Записка 49, §7. Функция порядка один в указанном месте и нулевого порядка в остальных местах слоя. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {w : Valuation M ℤᵐ⁰} {R : Subalgebra F M} {S : Finset (Valuation M ℤᵐ⁰)}

theorem order_strict {a x : M} (hx : x ≠ 0)
    (he : placeOrder v x < placeOrder v a) : v a < v x :=
  lt_of_not_ge fun hh => he.not_ge (order_ge_of_bound hx hh)

theorem CurveField.select_order [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hv : CurvePlace F v) (hr : AffineAt R v)
    (hs : ∀ w ∈ S, CurvePlace F w ∧ AffineAt R w) :
    ∃ t : M, t ≠ 0 ∧ placeOrder v t = 1 ∧ ∀ w ∈ S, w ≠ v → placeOrder w t = 0 := by
  obtain ⟨b,hb,c,_,hc,he⟩ := hr.2 _ hv.parameter.small.le
  have hc' : c ≠ 0 := by intro hz; rw [hz,map_zero] at hc; exact zero_ne_one hc
  have hb' : b ≠ 0 := fun hz => hv.parameter.1 (by rw [he,hz,zero_div])
  have ho : placeOrder v b = 1 := by
    have hh := hv.parameter.2
    rw [he,order_div v hb' hc',order_of_unit _ hc,sub_zero] at hh
    exact hh
  obtain ⟨a,_,ha,ht⟩ := hr.focus hv hs (a := 1) (map_one v).ge
  rw [one_mul] at ha
  simp only [one_mul] at ht
  obtain ⟨r,hc₀⟩ := h.residue hv ha.le
  let d := algebraMap F M r
  have hd : v d = 1 := by
    rw [v.map_sub_swap] at hc₀
    exact (v.map_eq_of_sub_lt (hc₀.trans_eq ha.symm)).trans ha
  have hd' : d ≠ 0 := by intro hz; rw [hz,map_zero] at hd; exact zero_ne_one hd
  let y := (d-a)^2
  have hy : v y < v (a*b) := by
    have hu : v (a*b) ≠ 0 := by rw [map_mul,ha,one_mul]; exact val_ne_zero _ hb'
    by_cases hz : d-a = 0
    · unfold y;rw [hz,zero_pow (by decide : 2 ≠ 0),map_zero]
      exact lt_of_le_of_ne zero_le' hu.symm
    have ha' : a ≠ 0 := by intro h0; rw [h0,map_zero] at ha; exact zero_ne_one ha
    apply order_strict (a := (d-a)^2) (mul_ne_zero ha' hb')
    have hl := (order_pos v hz).mpr (by rw [v.map_sub_swap];exact hc₀)
    rw [order_square _ hz,order_mul _ ha' hb',order_of_unit _ ha,ho]
    omega
  have hl : placeOrder v (y+a*b) = 1 := by
    unfold placeOrder
    rw [v.map_add_eq_of_lt_right hy,map_mul,ha,one_mul]
    exact ho
  refine ⟨y+a*b,by intro hz; simp [hz,placeOrder] at hl,hl,?_⟩
  intro w hw hn
  have hh := ht w hw hn
  have h₀ : w d = 1 := val_one_of_order hd' (((hs w hw).1).constant_order r)
  have h₁ : w y = 1 := by
    unfold y
    rw [map_pow,w.map_sub_eq_of_lt_left (hh.trans_eq h₀.symm),h₀,one_pow]
  have h₂ : w (a*b) < 1 := by
    rw [map_mul,mul_comm]
    exact mul_lt_one_of_nonneg_of_lt_one_right ((hs w hw).2.1 b hb) zero_le' hh
  exact order_of_unit w ((w.map_add_eq_of_lt_left (h₂.trans_eq h₁.symm)).trans h₁)

end Septic

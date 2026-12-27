import Septic.TangentWeights

/-! Записка 46, лемма 4. Производная по параметру кривой
сохраняет строгое сравнение двух положительных порядков.
Допускается тождественно неподвижная метка. -/
namespace Septic
open Finset
open scoped WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {A X : Label → M} {a b c d : M}
    {i j : Label} {δ : Derivation F M M}

def FirstMotion (v : Valuation M ℤᵐ⁰) (A t : Label → M) (i : Label) : Prop :=
  A i - t i ≠ 0 ∧ v (A i - t i) < 1 ∧
    ∀ j, j ≠ i → v (A j - t j) < v (A i - t i)

theorem FirstMotion.small {t : Label → M} (h : FirstMotion v A t i) (j) : v (A j-t j) < 1 := by
  by_cases he : j = i
  · exact he.symm ▸ h.2.1
  exact (h.2.2 _ he).trans h.2.1

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hv : CurvePlace F v)
    (hd : δ ≠ 0)
include h hv hd

theorem CurveField.derivative_lt {x y : M} (hx : x ≠ 0)
    (hu : v x < 1) (hy : v y < v x) : v (δ y) < v (δ x) := by
  have ha := (order_pos v hx).mpr hu
  have hn := val_ne_zero v (h.derivative_ne hd (hv.transcendental ha.ne'))
  by_cases he : y = 0
  · rw [he,map_zero,map_zero]
    exact lt_of_le_of_ne (WithZero.zero_le _) hn.symm
  have hb := (order_pos v he).mpr (hy.trans hu)
  have hn' := val_ne_zero v (h.derivative_ne hd (hv.transcendental hb.ne'))
  obtain ⟨π,hπ⟩ := uniformizer_order hv.1
  have hh : placeOrder v x < placeOrder v y := by
    rw [placeOrder,placeOrder,neg_lt_neg_iff,WithZero.log_lt_log (val_ne_zero v he)
      (val_ne_zero v hx)]
    exact hy
  have h₁ := h.derivative_order hv (π := π) hπ hd ha.ne'
  have h₂ := h.derivative_order hv (π := π) hπ hd hb.ne'
  have hu' : placeOrder v (δ x) < placeOrder v (δ y) := by omega
  rwa [placeOrder,placeOrder,neg_lt_neg_iff,WithZero.log_lt_log hn' hn] at hu'

theorem CurveField.first_motion {t : Label → M} (ht : ∀ j, δ (t j) = 0)
    (hm : FirstMotion v A t i) :
    v (δ (A i)) ≠ 0 ∧ ∀ j, j ≠ i → v (δ (A j)) < v (δ (A i)) := by
  constructor
  · have hh := (order_pos v hm.1).mpr hm.2.1
    have hu := val_ne_zero v (h.derivative_ne hd (hv.transcendental hh.ne'))
    rwa [map_sub,ht,sub_zero] at hu
  · intro j hj
    have hh := h.derivative_lt hv hd hm.1 hm.2.1 (hm.2.2 j hj)
    rwa [map_sub δ,map_sub δ,ht,ht,sub_zero,sub_zero] at hh

end Septic

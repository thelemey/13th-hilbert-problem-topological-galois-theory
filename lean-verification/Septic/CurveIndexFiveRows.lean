import Septic.PriceGenusRange
import Septic.PriceCastel

/-! Записка 04. §5. Пять численно возможных сочетаний степени, рода и сигнатуры. -/
namespace Septic.CurveIndex
open Price
variable {m r g g₀ : ℕ} {es : List ℕ}

def allowed : List ℕ := [2,3,4,5,6,7]

def Rows (m g : ℕ) (es : List ℕ) : Prop :=
  (m = 60 ∧ g = 31 ∧ es = [2,3,7]) ∨
  (m = 84 ∧ g = 169 ∧ es = [2,5,6]) ∨
  (m = 72 ∧ g = 199 ∧ es = [2,5,7]) ∨
  (m = 84 ∧ g = 274 ∧ es = [3,4,5]) ∨
  (m = 84 ∧ g = 379 ∧ es = [3,5,6])

instance (m g : ℕ) (es : List ℕ) : Decidable (Rows m g es) := by
  unfold Rows
  infer_instance

def rowCheck (m : ℕ) (es : List ℕ) : Bool :=
  let d := 2 + defects 2520 es - 5040
  decide (2520 ∣ m * joinOrders es → 4 ≤ d → d ≤ castelFormula m 9 →
    Rows m (d/2) es ∧ (d ≤ castelFormula m 13 → d/2 ≤ 169))

theorem all_orders (he : ∀ e ∈ es, e ∈ allowed) : joinOrders es ∣ 420 :=
  joinOrders_dvd.mpr fun e h => (show ∀ x ∈ allowed, x ∣ 420 by decide) e (he e h)

theorem multiple_six (he : ∀ e ∈ es, e ∈ allowed) (hd : 2520 ∣ m * joinOrders es) :
    6 ∣ m := by
  have hh : 6 * 420 ∣ m * 420 := hd.trans (Nat.mul_dvd_mul_left m (all_orders he))
  exact Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 420) hh

theorem upper_440 : ((List.range 90).all fun d => decide (castelFormula d 9 ≤ 880)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem rows_check : ((List.range 90).all fun d =>
    if 0 < d ∧ 6 ∣ d then (shortLists allowed).all (rowCheck d) else true) = true := by
  decide +kernel

end Septic.CurveIndex

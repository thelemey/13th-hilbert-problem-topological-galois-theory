import Septic.CurveIndexPencilSignOrder
import Septic.CurveIndexPencilGenus

/-! Записка 04. §7. Явная мероморфная форма с дивизором 8H или 9H на нормализации. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}
variable {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation k M M}
variable [CharZero k] [CharZero M] [IsAlgClosed k] (m : PencilModel k j s z)
variable (B : PencilLayers k j s)
include m B

def adjPower (j : ℕ) : ℤ := if j = 1 then 2 else -3
def adjDegree (j : ℕ) : ℤ := if j = 1 then 8 else 9

theorem PencilModel.adjunction (hd : d ≠ 0) (hv : CurvePlace k v) :
    canonicalCoeff d v + placeOrder v (d s / (evenParameter s z * s ^ adjPower j)) =
      adjDegree j * B.hyperplane v := by
  have hn := zpow_ne_zero (adjPower j) m.ne
  rw [order_div _ (m.fields.1.derivative_ne hd m.trans) (mul_ne_zero m.even_ne hn),
    order_mul _ m.even_ne hn,order_zpow,← add_sub_assoc]
  have he : canonicalCoeff d v + placeOrder v (d s) =
      ramificationTerm d s v - 2 * poleOrder v s := by
    unfold ramificationTerm
    omega
  rw [he,poleOrder,m.parameter_order B hv,m.sign_order B hv,PencilLayers.hyperplane]
  by_cases ht : v ∈ B.two
  · have hz : v ∉ B.seven := fun h =>
      (critical_data m.shape k).1 (B.two_mem.same B.seven_mem ht h)
    have hp : v ∉ B.poles := fun h =>
      ((B.poles_mem v).mp h).2.not_ge (order_nonneg _ (B.two_mem.integral ht))
    simp [m.term_two B hd ht,ht,hz,hp]
  by_cases hz : v ∈ B.seven
  · rw [m.term_seven B hd hz,if_neg ht,if_pos hz,if_pos hz,
      if_neg (disjoint_left.mp B.separate hz)]
    rcases m.shape with rfl|rfl <;> decide
  by_cases hp : v ∈ B.poles
  · simp only [m.term_poles B hd hp,if_neg ht,if_neg hz,if_pos hp]
    rcases m.shape with rfl|rfl <;> decide
  have ho : v ∉ B.two ∪ B.seven ∪ B.poles := by simp [ht,hz,hp]
  simp [m.term_outside B hd hv ho,ht,hz,hp]

theorem PencilModel.canonical (hd : d ≠ 0) :
    ∃ a : M, a ≠ 0 ∧ ∀ v, CurvePlace k v →
      canonicalCoeff d v + placeOrder v a = adjDegree j * B.hyperplane v :=
  ⟨_,div_ne_zero (m.fields.1.derivative_ne hd m.trans)
    (mul_ne_zero m.even_ne (zpow_ne_zero (adjPower j) m.ne)),fun _ hv => m.adjunction B hd hv⟩

end Septic.CurveIndex

import Septic.CurveIndexHurwitzFixed
import Septic.ThresholdFano

/-! Записка 04. §5. В транзитивном случае произведение двойной транспозиции и пятёрки имеет порядок семь. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {a b c g : Perm Label} {i j u v : Label}
open Threshold.Fano

def fiveLetters : Perm Label := perm ![1,2,3,4,0,5,6] ![4,0,1,2,3,5,6] (by decide)

theorem five_type : fiveLetters.cycleType = {5} := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2400000 in
theorem insert_two :
    ∀ i j : Label, i ≠ 5 → i ≠ 6 → j ≠ 5 → j ≠ 6 → i ≠ j →
      ∀ r, ((swap 5 i * swap 6 j * fiveLetters)^7) r = r := by
  decide +kernel

theorem five_product (h : Crosses a fiveLetters) (ha : TwoEdges a) :
    orderOf (a * fiveLetters) = 7 := by
  have hx : fiveLetters 5 = 5 := rfl
  have hy : fiveLetters 6 = 6 := rfl
  have hi := h.moved hx
  have hj := h.moved hy
  have hi' := h.apart ha hx hy
  have hj' := h.apart ha hy hx
  have he := ha.pair (i:=5) (u:=6) rfl rfl hi.symm hj.symm (by decide) hi'.symm
  have ht : (a * fiveLetters)^7 = 1 := by
    conv_lhs => lhs; lhs; rw [he]
    exact Equiv.ext (insert_two _ _ hi hi' hj' hj (a.injective.ne (by decide)))
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one ht) with hh|hh
  · have hh' := congrArg (fun p : Perm Label => p 5) (orderOf_eq_one_iff.mp hh)
    exact (hi hh').elim
  exact hh

theorem Crosses.order_seven (h : Crosses a b) (ha : TwoEdges a) (hb : b.cycleType = {5}) :
    orderOf (a*b) = 7 := by
  obtain ⟨g,he⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr (hb.trans five_type.symm))
  have ht := h.transport g
  rw [he] at ht
  have hh := five_product ht (ha.transport g)
  rw [← he,mul_assoc, mul_assoc g b g⁻¹, inv_mul_cancel_left,← mul_assoc,
    mul_assoc g a b,← lcm_cycleType,cycleType_conj,lcm_cycleType] at hh
  exact hh

end Septic.CurveIndex

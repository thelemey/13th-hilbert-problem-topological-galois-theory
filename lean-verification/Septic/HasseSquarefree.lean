import Septic.HasseBezout
import Septic.FrobeniusCritical
import Mathlib.Tactic.ComputeDegree

/-! Записка 55. §2, (3). Степень 42 и отсутствие кратных нулей дискриминанта в характеристике 17. -/
namespace Septic.HasseWitt
variable {R : Type} [CommRing R]
open scoped Classical

open Frobenius Polynomial

set_option maxHeartbeats 1300000 in
theorem reduce_disc (t : R) (h : (17:R) = 0) : disc t = disc17 t := by
  unfold disc disc17
  linear_combination (-2744*t^42 - 813*t^33 + 22413*t^31 + 2541*t^28 - 26149*t^25 - 60*t^24 - 1324*t^23
    + 1897*t^22 - 54476*t^20 + 15*t^19 + 184*t^18 - 10871*t^17 - 5534*t^16 + 101689*t^14
    + 271*t^13 + 5662*t^12 + 23751*t^11 + 35309*t^9 - 47515*t^8 - 1142*t^7 - 6846*t^6
    - 11622*t^5 - 49432*t^3 - 48444) * h

variable (k : Type) [Field k] [CharP k 17]

theorem seventeen_poly : (17:k[X]) = 0 := by
  simpa only [map_ofNat,map_zero] using congrArg (C : k →+* k[X]) (seventeen_eq_zero k)

set_option maxHeartbeats 1500000 in
theorem derivative_disc : derivative (disc (X:k[X])) = slope17 (X:k[X]) := by
  rw [reduce_disc _ (seventeen_poly k)]
  unfold disc17 slope17
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_X_pow,
    derivative_ofNat,derivative_neg,zero_mul,zero_add]
  norm_num only [Nat.cast_ofNat,map_ofNat,Nat.reduceSub]
  linear_combination (-20*X^41 - 6*X^32 + 5*X^30 + 5*X^27 + 7*X^24 - 6*X^23 + 11*X^22 + 9*X^21 - 9*X^19
    + X^18 - 3*X^17 + 7*X^16 - 2*X^15 + 6*X^13 + X^12 - 3*X^11 - 5*X^10 - 2*X^8 - 2*X^7
    + X^6 + 2*X^5 + 2*X^4 - X^2) * seventeen_poly k

set_option maxHeartbeats 1600000 in
theorem disc_degree : (disc (X:k[X])).natDegree = 42 := by
  let q : k[X] := -3*X^33 + 3*X^31 + 3*X^28 + 5*X^25 - 4*X^24 + 8*X^23 + 7*X^22 - 8*X^20 + X^19
    - 3*X^18 + 7*X^17 - 2*X^16 + 7*X^14 + X^13 - 4*X^12 - 7*X^11 - 3*X^9 - 5*X^8 + 2*X^7
    + 7*X^6 + 6*X^5 - 6*X^3 + 5
  have hq : q.natDegree ≤ 33 := by unfold q;compute_degree!
  have hn : (-8:k) ≠ 0 := by
    refine neg_ne_zero.mpr ?_
    exact_mod_cast (show (↑(8:ℕ) : k) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)
  have he : disc17 (X:k[X]) = C (-8:k)*X^42 + q := by
    rw [map_neg,map_ofNat]
    unfold disc17 q
    ring
  rw [reduce_disc _ (seventeen_poly k),he,natDegree_add_eq_left_of_natDegree_lt,
    natDegree_C_mul_X_pow _ _ hn]
  rw [natDegree_C_mul_X_pow _ _ hn]
  omega

theorem disc_separable : (disc (X:k[X])).Separable := by
  change IsCoprime _ (derivative _)
  rw [derivative_disc,reduce_disc _ (seventeen_poly k)]
  exact bezout X (seventeen_poly k)

theorem disc_roots [IsAlgClosed k] :
    Fintype.card ((disc (X:k[X])).rootSet k) = 42 :=
  (card_rootSet_eq_natDegree (disc_separable k) (IsAlgClosed.splits_codomain _)).trans (disc_degree k)

end Septic.HasseWitt

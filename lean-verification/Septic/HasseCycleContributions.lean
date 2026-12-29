import Septic.HasseCycleParts
import Septic.HasseCycleFibers
import Septic.HasseCycleTrace

/-! Записка 55. §5. Сравнение с суммой миноров в каждом слое, включая оба разветвлённых слоя и член при степени 16d на бесконечности. -/
namespace Septic.HasseWitt


namespace Cycles

open Finset Polynomial Frobenius

theorem trace_from_cycles (k : Type) [Field k] [CharP k 17] (four : Bool) :
    (HW k four).trace = (total four : k) := by
  rw [traces]
  cases four <;> norm_num [totals.1,totals.2]

def numberAt (four : Bool) (t j : ℕ) :=
  let I := code four j
  if t = 17 then minorCoeff four I I (16 * (width four j + 1))
  else minor four t I I % 17

def sumAt (four : Bool) (t : ℕ) := accumulate (numberAt four t) 15

def representative (four : Bool) (t : ℕ) := (average four t + 17).toNat

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem checked_sums (four : Bool) (t : Fin 18) :
    sumAt four t.val % 17 = representative four t.val % 17 ∧
      (representative four t.val : ℤ) = average four t.val + 17 := by
  cases four <;> fin_cases t <;> decide +kernel

variable (k : Type) [Field k] [CharP k 17] {four : Bool}

noncomputable def contribution (t : Fin 18) (I : Parts four) : k :=
  if t.val = 17 then (wedgeMatrix (X:k[X]) I I).det.coeff (16 * partWeight I)
  else (wedgeMatrix (t.val:k) I I).det

theorem cast_at (t : Fin 18) (four : Bool) (j : Fin 15) :
    (numberAt four t.val j.val : k) = contribution k t (partAt four j) := by
  simp only [numberAt,contribution,matrixAt,weightAt]
  by_cases ht : t.val = 17
  · rw [if_pos ht,if_pos ht]
    exact cast_coeff k _ _ _ _ (safe_code four j)
  rw [if_neg ht,if_neg ht,← CharP.natCast_eq_natCast_mod k 17]
  exact (map_minor (Nat.castRingHom k) four t.val (code four j.val) (code four j.val)).trans
    (minor_formula (sixteen k) four (t.val:k) _ _)

theorem sum_at (four : Bool) (t : Fin 18) :
    (∑ I : Parts four, contribution k t I) = (average four t.val : k) := by
  have he : (sumAt four t.val : k) = (average four t.val : k) := by
    obtain ⟨ha,hb⟩ := checked_sums four t
    rw [CharP.natCast_eq_natCast_mod k 17 (sumAt four t.val),ha,
      ← CharP.natCast_eq_natCast_mod k 17,← Int.cast_natCast,hb,Int.cast_add,Int.cast_ofNat,
      seventeen_eq_zero k,add_zero]
  rw [← he,sumAt,accumulate_eq,Nat.cast_sum,← Equiv.sum_comp (partsEquiv four)
    (fun I : Parts four => contribution k t I)]
  exact sum_congr rfl fun j _ => (cast_at k t four j).symm

end Cycles

end Septic.HasseWitt

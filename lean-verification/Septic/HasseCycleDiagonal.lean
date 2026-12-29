import Septic.HasseCycleContributions

/-! Записка 55. §5. Сумма по слоям отдельно для каждого из тридцати главных миноров, вплоть до диагонали (5). -/
namespace Septic.HasseWitt


namespace Cycles

open Finset Polynomial

def sliceEntry (four : Bool) (j i : ℕ) :=
  minorCoeff four (code four j) (code four j) (16*(i+1))

def sliceSum (four : Bool) (j : ℕ) :=
  accumulate (sliceEntry four j) (width four j)

def columnSum (four : Bool) (j : ℕ) :=
  accumulate (fun t => numberAt four t j) 18

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem checked_diagonals (four : Bool) (j : Fin 15) :
    (columnSum four j.val + sliceSum four j.val) % 17 = 0 := by
  cases four <;> fin_cases j <;> decide +kernel

variable (k : Type) [Field k] [CharP k 17] {four : Bool}

omit [CharP k 17] in
theorem diagonal_coeff (I : Parts four) (a : ↥(Ico 1 (partWeight I))) :
    HW k four ⟨I,a⟩ ⟨I,a⟩ = (wedgeMatrix (X:k[X]) I I).det.coeff (16 * a.val) := by
  change (if a.val ≤ 17*a.val then
    (wedgeMatrix (X:k[X]) I I).det.coeff (17*a.val-a.val) else 0) = _
  rw [if_pos (by omega),show 17*a.val-a.val = 16*a.val by omega]

def levels (d : ℕ) : Fin (d-1) ≃ ↥(Ico 1 d) where
  toFun i := ⟨i.val+1,mem_Ico.mpr (by omega)⟩
  invFun a := ⟨a.val-1,by
    obtain ⟨h,h'⟩ := mem_Ico.mp a.property
    omega⟩
  left_inv i := Fin.ext (by change i.val+1-1 = i.val;omega)
  right_inv a := Subtype.ext (by
    obtain ⟨h,h'⟩ := mem_Ico.mp a.property
    change a.val-1+1 = a.val
    omega)

theorem levels_val (d : ℕ) (i : Fin (d-1)) : (levels d i).val = i.val + 1 := rfl

theorem slice_as_diagonal (four : Bool) (j : Fin 15) :
    (sliceSum four j.val : k) =
      ∑ a : ↥(Ico 1 (partWeight (partAt four j))),
        HW k four ⟨partAt four j,a⟩ ⟨partAt four j,a⟩ := by
  rw [← Equiv.sum_comp (levels (partWeight (partAt four j)))
    (fun a => HW k four ⟨partAt four j,a⟩ ⟨partAt four j,a⟩)]
  simp only [diagonal_coeff,levels_val,matrixAt]
  rw [weightAt,Nat.add_sub_cancel,sliceSum,accumulate_eq,Nat.cast_sum]
  exact sum_congr rfl fun i _ => cast_coeff k _ _ _ _ (safe_code four j)

theorem sum_for_minor (I : Parts four) :
    (∑ t : Fin 18, contribution k t I) +
      (∑ a : ↥(Ico 1 (partWeight I)), HW k four ⟨I,a⟩ ⟨I,a⟩) = 0 := by
  obtain ⟨j,rfl⟩ := (partsEquiv four).surjective I
  have h : ((columnSum four j.val + sliceSum four j.val : ℕ) : k) = 0 := by
    rw [CharP.natCast_eq_natCast_mod k 17,checked_diagonals,Nat.cast_zero]
  rw [Nat.cast_add,slice_as_diagonal,columnSum,accumulate_eq,Nat.cast_sum] at h
  simp only [cast_at] at h
  exact h

theorem trace_by_fibers (four : Bool) :
    (HW k four).trace = -∑ t : Fin 18, (average four t.val : k) := by
  change (∑ i : Mode four, HW k four i i) = _
  rw [Fintype.sum_sigma]
  simp only [← sum_at k four]
  conv_rhs => rw [sum_comm,← sum_neg_distrib]
  exact sum_congr rfl fun I _ => eq_neg_iff_add_eq_zero.mpr
    ((add_comm _ _).trans (sum_for_minor k I))

end Cycles

end Septic.HasseWitt

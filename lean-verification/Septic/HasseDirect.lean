import Septic.HassePairings

/-! Записка 55. §3. Первая свёртка не меняется при добавлении постоянных и восстанавливает все коэффициенты. -/
namespace Septic.HasseWitt
open Finset Matrix Frobenius
open scoped Classical
variable {M N : Type} [Field M] [Field N] {four : Bool}
    {W : Label → Label → M} {i j : Label}

def pairing (W : Label → Label → M) (x y : Label → M) :=
  ∑ i, ∑ j, W i j * (x i * y j)

theorem pairing_skew (h : Frobenius.Balanced W) (x y : Label → M) :
    pairing W y x = -pairing W x y := by
  unfold pairing
  rw [sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [h.skew,neg_mul,mul_comm (y j)]

theorem contraction_two (h : Frobenius.Balanced W) (v : Fin 2 → Label → M) :
    contraction W false v = 2 * pairing W (v 0) (v 1) := by
  have he (i j : Label) : kernelMinor M i j false v = v 0 i * v 1 j - v 1 i * v 0 j := by
    rw [kernel_pair,mul_comm (v 1 i)]
  simp only [contraction_apply,he,mul_sub,sum_sub_distrib]
  change pairing W (v 0) (v 1) - pairing W (v 1) (v 0) = _
  rw [pairing_skew h (v 0),sub_neg_eq_add,two_mul]

theorem pairing_right (h : Frobenius.Balanced W) (x y : Label → M) (c : M) :
    pairing W x (fun j => c + y j) = pairing W x y := by
  unfold pairing
  apply sum_congr rfl
  intro i _
  simp only [mul_add,sum_add_distrib,← sum_mul,h.rows,zero_mul,zero_add]

theorem direct_constants (h : Frobenius.Balanced W) : IgnoresConstants (contraction W false) := by
  intro c v
  rw [contraction_two h,contraction_two h,pairing_right h,
    pairing_skew h (v (1:Fin 2)),pairing_right h,pairing_skew h (v (0:Fin 2)),neg_neg]

theorem direct_injective [CharP M 17] (h : Frobenius.Balanced W) (hz : contraction W false = 0) :
    W = 0 := by
  funext i j
  have he := contraction_two h ![unitRow M i,unitRow M j]
  rw [hz,AlternatingMap.zero_apply,eq_comm] at he
  have hh := (mul_eq_zero.mp he).resolve_left (two_ne M)
  simpa [pairing,unitRow,ite_mul,mul_ite] using hh

theorem full_constants (i j : Label) (c : Fin 4 → M) (v : Fin 4 → Label → M) :
    kernelMinor M i j true (fun a l => c a + v a l) = kernelMinor M i j true v := by
  rw [kernel_full,kernel_full]
  apply det_eq_of_forall_row_eq_smul_add_const (vecCons 0 (vecCons 0 (vecCons 0 c))) 0 rfl
  intro a l
  fin_cases a <;> simp [fullRows,add_comm]
  all_goals exact add_comm _ _

theorem complement_constants (W : Label → Label → M) :
    IgnoresConstants (contraction W true) := by
  intro c v
  simp only [contraction_apply,full_constants]

end Septic.HasseWitt

import Septic.HasseLU
import Septic.HasseCoefficient
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Записка 55. §5. Переход от равенств целых чисел к определителю над произвольным полем характеристики 17. -/
namespace Septic.HasseWitt
open Finset
variable {n : ℕ} {L U : ℕ → ℕ}
variable {H : ℕ → ℕ} {σ : ℕ}
variable {four : Bool} {data : ℕ} (k : Type) [Field k] [CharP k 17]

def asMatrix (w n : ℕ) (H : ℕ → ℕ) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => (digit w (H i.val) j.val : k)

theorem asMatrix_eq (h : noCarry four data n = true)
    (hr : ∀ i j : Fin n, digit 5 (H i.val) j.val =
      number four (codeAt data i.val) (codeAt data j.val)) :
    hasse k four data n = asMatrix k 5 n H := by
  ext i j
  rw [hasse_entry h,asMatrix,Matrix.of_apply,hr]

omit [CharP k 17] in
theorem det_lower (h : factors n L U = true) : (asMatrix k 5 n L).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · apply prod_eq_one
    intro i _
    rw [asMatrix,Matrix.of_apply,(factors_spec h _ _ i.isLt i.isLt).2.2.2.2 rfl,Nat.cast_one]
  intro i j hij
  rw [asMatrix,Matrix.of_apply,(factors_spec h _ _ i.isLt j.isLt).2.2.1 hij,Nat.cast_zero]

theorem det_upper (h : factors n L U = true) :
    (asMatrix k 16 n U).det = ((diagonal U n % 17 : ℕ) : k) := by
  rw [Matrix.det_of_upperTriangular]
  · rw [← CharP.natCast_eq_natCast_mod k 17,diagonal_eq,Nat.cast_prod]
    rfl
  intro i j hij
  rw [asMatrix,Matrix.of_apply,(factors_spec h _ _ i.isLt j.isLt).2.2.2.1 hij,Nat.cast_zero]

theorem asMatrix_mul (hn : n ≤ 195) (h : factors n L U = true)
    (hc : multiplyOK n H L U σ = true) (τ : Equiv.Perm (Fin n))
    (ht : ∀ i : Fin n, (τ i).val = digit 8 σ i.val) :
    (asMatrix k 5 n H).submatrix τ id = asMatrix k 5 n L * asMatrix k 16 n U := by
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.mul_apply,asMatrix,Matrix.of_apply,id_eq,ht i]
  rw [← product_spec hn h hc i j,← CharP.natCast_eq_natCast_mod k 17,Nat.cast_sum]
  simp only [Nat.cast_mul]

theorem asMatrix_det (hn : n ≤ 195) (h : factors n L U = true)
    (hc : multiplyOK n H L U σ = true) (τ : Equiv.Perm (Fin n))
    (ht : ∀ i : Fin n, (τ i).val = digit 8 σ i.val) :
    (τ.sign : k) * (asMatrix k 5 n H).det = ((diagonal U n % 17 : ℕ) : k) := by
  rw [← Matrix.det_permute,asMatrix_mul k hn h hc τ ht,Matrix.det_mul,
    det_lower k h,det_upper k h,one_mul]

theorem asMatrix_trace :
    (asMatrix k 5 n H).trace = ((accumulate (fun i => digit 5 (H i) i) n % 17 : ℕ) : k) := by
  rw [← CharP.natCast_eq_natCast_mod k 17,accumulate_eq,Nat.cast_sum]
  rfl

end Septic.HasseWitt

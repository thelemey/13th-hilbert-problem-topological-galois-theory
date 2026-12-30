import Septic.NinetyHodgeDiagonal
import Septic.NinetyHodgeMoments
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Записка 52. §4. Критерий заданного списка весов по следам степеней. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {A C : Matrix ι ι k}

theorem trace_intertwine {d : ι → k} (hc : C.det ≠ 0) (h : C * A = diagonal d * C)
    (n : ℕ) : (A^n).trace = ∑ i, d i ^ n := by
  have he (m : ℕ) : C * A^m = diagonal (fun i => d i^m) * C := by
    induction m with
    | zero => simp [Matrix.diagonal_one]
    | succ m ih =>
      rw [pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,h,← Matrix.mul_assoc,
        diagonal_mul_diagonal]
      simp only [pow_succ]
  let D := diagonal (fun i => d i ^ n)
  have hc' := isUnit_iff_ne_zero.mpr hc
  calc
    _ = Matrix.trace (C⁻¹ * (C * A^n)) := by rw [Matrix.nonsing_inv_mul_cancel_left C _ hc']
    _ = Matrix.trace ((D * C) * C⁻¹) := by rw [he,Matrix.trace_mul_comm]
    _ = _ := by rw [Matrix.mul_nonsing_inv_cancel_right _ _ hc',trace_diagonal]

theorem spectrum_of_traces [CharZero k] [IsAlgClosed k]
    (hn : 0 < n) (ha : A^n = 1) {t : k} (ht : t^n = 1) (j : ι → ℕ)
    (h : ∀ a : Fin n, (A^a.val).trace = ∑ i, (t^(j i))^a.val) :
    SpectrumAt A t j := by
  have hp (m : ℕ) : (A^m).trace = ∑ i, (t^(j i))^m := by
    have hu (i : ι) : (t^(j i))^n = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,ht,one_pow]
    have he := h ⟨m%n,Nat.mod_lt _ hn⟩
    conv_lhs => rw [← Nat.mod_add_div m n,pow_add,pow_mul,ha,one_pow,mul_one]
    rw [he]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [← Nat.mod_add_div m n,pow_add,pow_mul,hu,one_pow,mul_one]
  obtain ⟨C,d,hc,hd⟩ := finite_diagonal A hn ha
  obtain ⟨p,hp'⟩ := permute_by_powers (f:=d) (g:=fun i => t^(j i))
    (fun m => (trace_intertwine hc hd m).symm.trans (hp m))
  let B : Matrix ι ι k := Matrix.of fun i => C (p i)
  have hu := Matrix.linearIndependent_rows_iff_isUnit.mpr
    (C.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hc))
  have hb : IsUnit B := Matrix.linearIndependent_rows_iff_isUnit.mp (hu.comp p p.injective)
  refine ⟨B,isUnit_iff_ne_zero.mp (B.isUnit_iff_isUnit_det.mp hb),fun i a => ?_⟩
  have he := congrFun (congrFun hd (p i)) a
  rw [Matrix.diagonal_mul,hp'] at he
  exact he

end Hodge

end Septic.Ninety

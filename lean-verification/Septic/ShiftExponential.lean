import Septic.ShiftJordan
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Nilpotent.Exp

/-! Записка 61, §1. Сдвиг аргумента — экспонента оператора N.
Член порядка 6 остаётся в формуле Тейлора до перехода к фактору. -/
namespace Septic.InputShift
open Polynomial Module
noncomputable section
variable {M : Type} [Field M]

theorem coords_derivative (P : M[X]) (hp : P.natDegree ≤ 6) :
    coords M (derivative P) = N M (coords M P) := by
  ext i
  rw [coords_apply,coeff_derivative]
  change _ = if h : i.val+1 < 6 then coords M P ⟨i.val+1,h⟩ else 0
  split
  · rw [coords_apply]
    change _ = (↑(i.val+1+1).factorial : M) * P.coeff (i.val+1+1)
    rw [Nat.factorial_succ (i.val+1),Nat.cast_mul]
    push_cast
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul,mul_zero]

theorem coords_iterate (P : M[X]) (hp : P.natDegree ≤ 6) (j : ℕ) :
    coords M (derivative^[j] P) = (N M ^ j) (coords M P) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',coords_derivative _ ((natDegree_iterate_derivative P j).trans
      ((Nat.sub_le _ _).trans hp)),ih,pow_succ',Module.End.mul_apply]

variable [CharZero M]

theorem translate_sum (t : M) (P : M[X]) (hp : P.natDegree ≤ 6) :
    taylor t P = ∑ j ∈ Finset.range 7, (t^j / (j.factorial : M)) • derivative^[j] P := by
  apply Polynomial.funext
  intro z
  have hb : (taylor z P).natDegree < 7 := by rw [natDegree_taylor]; omega
  rw [taylor_eval,add_comm,← taylor_eval,eval_eq_sum_range' hb,eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [taylor_coeff,← factorial_smul_hasseDeriv,LinearMap.smul_apply,eval_smul,eval_smul,
    smul_eq_mul,nsmul_eq_mul,← mul_assoc,div_mul_cancel₀ _ (factorial_ne M _),mul_comm]

def translate (t : M) : Module.End M (W M) :=
  (coords M).comp ((taylor t).comp (reprPoly M))

theorem translate_coords (t : M) (P : M[X]) (hp : P.natDegree ≤ 6) :
    translate t (coords M P) = coords M (taylor t P) := by
  simp only [translate,LinearMap.comp_apply,repr_coords P hp,map_sub,taylor_C,coords_constant,sub_zero]

theorem representative (t : M) (P : M[X]) (hp : P.natDegree ≤ 6) :
    reprPoly M (translate t (coords M P)) = taylor t P - C (P.eval t) := by
  rw [translate_coords t P hp,repr_coords _ (by rwa [natDegree_taylor]),taylor_eval,zero_add]

theorem translate_add (s t : M) (v : W M) :
    translate s (translate t v) = translate (s+t) v := by
  have he (r : M) : translate r v = coords M (taylor r (reprPoly M v)) := rfl
  rw [he t,translate_coords _ _ (by rw [natDegree_taylor]; exact repr_degree _),taylor_taylor,he]

theorem translate_expansion (t : M) (v : W M) :
    translate t v = ∑ j ∈ Finset.range 6, (t^j / (j.factorial : M)) • (N M ^ j) v := by
  change coords M (taylor t (reprPoly M v)) = _
  rw [translate_sum _ _ (repr_degree _),map_sum]
  simp only [map_smul,coords_iterate _ (repr_degree _),coords_repr]
  rw [Finset.sum_range_succ,nilpotent,LinearMap.zero_apply,smul_zero,add_zero]

theorem translate_exp (t : M) : translate t = IsNilpotent.exp (t • N M) := by
  have hn : (t • N M) ^ 6 = 0 := by rw [smul_pow,nilpotent,smul_zero]
  rw [IsNilpotent.exp_eq_sum hn]
  apply LinearMap.ext
  intro v
  funext i
  rw [translate_expansion,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [smul_pow,Pi.smul_apply,Rat.smul_def,div_eq_mul_inv,mul_assoc,mul_left_comm]

end
end Septic.InputShift

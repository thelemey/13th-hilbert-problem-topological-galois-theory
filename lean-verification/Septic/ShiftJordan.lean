import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Записка 61, §1. Координаты в базисе [Xʲ/j!] на факторе по константам.
В Lean индекс i : Fin 6 отвечает степени i+1. -/
namespace Septic.InputShift
open Polynomial Module
noncomputable section
variable {M : Type} [Field M]

abbrev W (M : Type) := Fin 6 → M

def coords (M : Type) [Field M] : M[X] →ₗ[M] W M where
  toFun P i := (↑(i.val+1).factorial : M) * P.coeff (i.val+1)
  map_add' P Q := by ext i; simp [mul_add]
  map_smul' a P := by ext i; simp [mul_left_comm]

theorem coords_apply (P : M[X]) (i : Fin 6) :
    coords M P i = (↑(i.val+1).factorial : M) * P.coeff (i.val+1) := rfl

theorem coords_constant (c : M) : coords M (C c) = 0 := by
  ext i
  simp [coords_apply]

theorem output_shift (P : M[X]) (t : M) : coords M (P+C t) = coords M P := by
  rw [map_add,coords_constant,add_zero]

def N (M : Type) [Field M] : Module.End M (W M) where
  toFun v i := if h : i.val+1 < 6 then v ⟨i.val+1,h⟩ else 0
  map_add' v w := by ext i; by_cases h : i.val+1 < 6 <;> simp [h]
  map_smul' a v := by ext i; by_cases h : i.val+1 < 6 <;> simp [h]

theorem power_apply (d : ℕ) (v : W M) (i : Fin 6) :
    (N M ^ d) v i = if h : i.val+d < 6 then v ⟨i.val+d,h⟩ else 0 := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (if h : i.val+1 < 6 then (N M ^ d) v ⟨i.val+1,h⟩ else 0) = _
    split
    · rw [ih]
      simp only [show i.val+1+d = i.val+d.succ by omega]
    · rw [dif_neg (by omega)]

theorem nilpotent (M : Type) [Field M] : N M ^ 6 = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  rw [power_apply,dif_neg (by omega)]
  rfl

theorem power_five_ne (M : Type) [Field M] : N M ^ 5 ≠ 0 := by
  intro h
  have he := congrArg (fun T : Module.End M (W M) => T (fun _ => 1) 0) h
  simp [power_apply] at he

theorem lower_basis (M : Type) [Field M] (j : Fin 6) :
    N M (Pi.single j 1) = if j.val = 0 then 0 else Pi.single ⟨j.val-1,by omega⟩ 1 := by
  ext i
  fin_cases i <;> fin_cases j <;> simp [N]

variable [CharZero M]

theorem factorial_ne (M : Type) [Field M] [CharZero M] (i : ℕ) :
    (↑i.factorial : M) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)

theorem normalized_monomial (j : Fin 6) :
    coords M (C (↑(j.val+1).factorial : M)⁻¹ * X^(j.val+1)) = Pi.single j 1 := by
  ext i
  rw [coords_apply,coeff_C_mul_X_pow,Pi.single_apply]
  by_cases h : i = j
  · subst i; simp; exact mul_inv_cancel₀ (factorial_ne M _)
  · simp [h,show i.val ≠ j.val from fun he => h (Fin.ext he)]

theorem filtration (P : M[X]) (hp : P.natDegree ≤ 6) (d : ℕ) :
    (N M ^ d) (coords M P) = 0 ↔ P.natDegree ≤ d := by
  constructor
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hj6 : 6 < j
    · exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj6)
    let i : Fin 6 := ⟨j-1-d,by omega⟩
    have hi : i.val + d + 1 = j := by unfold i; simp; omega
    have he := congrFun h i
    rw [power_apply,dif_pos (by omega),coords_apply] at he
    change (↑(i.val+d+1).factorial : M) * P.coeff (i.val+d+1) = 0 at he
    rw [hi] at he
    exact (mul_eq_zero.mp he).resolve_left (factorial_ne M _)
  · intro h
    ext i
    rw [power_apply]
    split
    · rw [coords_apply,coeff_eq_zero_of_natDegree_lt (by simp; omega),mul_zero]
      rfl
    · rfl

theorem coords_zero (P : M[X]) (hp : P.natDegree ≤ 6) :
    coords M P = 0 ↔ ∃ c : M, P = C c := by
  have h := filtration P hp 0
  rw [pow_zero,Module.End.one_apply,Nat.le_zero,natDegree_eq_zero] at h
  exact h.trans (exists_congr (fun _ => eq_comm))

omit [CharZero M] in
theorem project_degree (P : degreeLT M 7) : P.val.natDegree ≤ 6 := by
  by_cases hz : P.val = 0
  · simp [hz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp P.property))

def project (M : Type) [Field M] : degreeLT M 7 →ₗ[M] W M :=
  (coords M).comp (degreeLT M 7).subtype

theorem mem_ker_project (P : degreeLT M 7) :
    P ∈ LinearMap.ker (project M) ↔ ∃ c : M, P.val = C c :=
  coords_zero P.val (project_degree P)

def liftCoords (M : Type) [Field M] : W M →ₗ[M] (Fin 7 → M) where
  toFun v := Fin.cases 0 (fun i => v i / (↑(i.val+1).factorial : M))
  map_add' v w := by ext i; cases i using Fin.cases <;> simp [add_div]
  map_smul' a v := by ext i; cases i using Fin.cases <;> simp [mul_div_assoc]

def reprPoly (M : Type) [Field M] : W M →ₗ[M] M[X] :=
  (degreeLT M 7).subtype.comp ((degreeLTEquiv M 7).symm.toLinearMap.comp (liftCoords M))

omit [CharZero M] in
theorem repr_coeff (v : W M) (i : Fin 7) :
    (reprPoly M v).coeff i.val = liftCoords M v i :=
  congrFun ((degreeLTEquiv M 7).apply_symm_apply (liftCoords M v)) i

omit [CharZero M] in
theorem repr_zero (v : W M) : (reprPoly M v).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero,show (0 : ℕ) = (0 : Fin 7).val by rfl,repr_coeff]
  simp [liftCoords]

omit [CharZero M] in
theorem repr_degree (v : W M) : (reprPoly M v).natDegree ≤ 6 := by
  have hh : reprPoly M v ∈ degreeLT M 7 :=
    ((degreeLTEquiv M 7).symm (liftCoords M v)).property
  by_cases hz : reprPoly M v = 0
  · simp [hz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp hh))

theorem coords_repr (v : W M) : coords M (reprPoly M v) = v := by
  ext i
  rw [coords_apply,show i.val+1 = i.succ.val from rfl,repr_coeff]
  simp [liftCoords,div_eq_mul_inv,mul_left_comm]
  rw [mul_inv_cancel₀ (factorial_ne M _),mul_one]

theorem repr_coords (P : M[X]) (hp : P.natDegree ≤ 6) :
    reprPoly M (coords M P) = P - C (P.eval 0) := by
  have hm := (natDegree_sub_le (reprPoly M (coords M P)) P).trans (max_le (repr_degree _) hp)
  obtain ⟨c,hc⟩ := (coords_zero _ hm).mp (by rw [map_sub,coords_repr,sub_self])
  have he := congrArg (eval 0) hc
  rw [eval_sub,repr_zero,eval_C,zero_sub] at he
  rw [← he,map_neg] at hc
  exact sub_eq_iff_eq_add.mp hc |>.trans (by ring)

def quotientCoords (M : Type) [Field M] [CharZero M] :
    ((degreeLT M 7) ⧸ LinearMap.ker (project M)) ≃ₗ[M] W M :=
  (project M).quotKerEquivOfSurjective (fun v =>
    ⟨(degreeLTEquiv M 7).symm (liftCoords M v),coords_repr v⟩)

end
end Septic.InputShift

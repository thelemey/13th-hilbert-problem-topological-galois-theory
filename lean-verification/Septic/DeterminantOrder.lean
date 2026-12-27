import Septic.PoleTrace

/-! Записка 45. Оценка определителя по порядкам строк и столбцов.
Переход от определителя следов над F(x) к матрице над M. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {K : IntermediateField F M} {a : M}
    {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem exp_sum (s : Finset ι) (a : ι → ℤ) :
    WithZero.exp (∑ i ∈ s, a i) = ∏ i ∈ s, WithZero.exp (a i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,WithZero.exp_zero]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,WithZero.exp_add,ih]

theorem order_from_val {m : ℤ} (ha : a ≠ 0) (hh : v a ≤ WithZero.exp m) :
    -m ≤ placeOrder v a := by
  rw [placeOrder,neg_le_neg_iff,← WithZero.exp_le_exp,WithZero.exp_log (val_ne_zero v ha)]
  exact hh

theorem val_from_order {m : ℤ} (ha : a ≠ 0) (hh : placeOrder v a = -m) :
    v a = WithZero.exp m := by
  rw [placeOrder,neg_inj] at hh
  rw [← hh,WithZero.exp_log (val_ne_zero _ ha)]

theorem val_determinant (A : Matrix ι ι M) (r c : ι → ℤ)
    (h : ∀ i j, v (A i j) ≤ WithZero.exp (r i + c j)) :
    v A.det ≤ WithZero.exp ((∑ i, r i) + ∑ j, c j) := by
  rw [Matrix.det_apply']
  apply v.map_sum_le
  intro σ _
  have hs : v ((Equiv.Perm.sign σ : ℤ) : M) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
  rw [map_mul,hs,one_mul,map_prod,← Equiv.sum_comp σ r,← sum_add_distrib,exp_sum]
  exact prod_le_prod (fun _ _ => WithZero.zero_le _) (fun i _ => h (σ i) i)

noncomputable def traceArray (K : IntermediateField F M) (u : ι → M) : Matrix ι ι M :=
  Matrix.of (fun i j => localTrace K (u i*u j))

theorem trace_array_det (K : IntermediateField F M) (u : ι → M) :
    (traceArray K u).det = algebraMap K M (Algebra.discr K u) := by
  rw [Algebra.discr_def,RingHom.map_det]
  congr 1

end Septic

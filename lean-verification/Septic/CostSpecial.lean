import Septic.CostMoments

/-! Записка 60. §4. Рекурсия для специального слоя с r совпадающими значениями. -/
namespace Septic.Cost
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {u v : Fin m → M} {x y : Fin n → M}

def Special (r : ℕ) (u : Fin m → M) : Prop :=
  ∀ j : Fin m, ∑ i, u i ^ (j.val+1) = -(r:M)

namespace Special

theorem recurrence (h : Special r u) {j : ℕ} (hj : j < m) :
    (rev u).coeff (j+1) * ((j:M)+1) = (rev u).coeff j * ((j:M)+r) := by
  have he (d : ℕ) (hd : d < m) :
      (rev u).coeff (d+1) * ((d:M)+1) = (∑ i ∈ range (d+1), (rev u).coeff i) * r := by
    rw [newton,sum_mul,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have he : ∑ l, u l ^ (d-i+1) = -(r:M) := h ⟨d-i,by omega⟩
    rw [he,mul_neg,neg_neg]
  rw [he j hj,sum_range_succ,add_mul]
  obtain _|j := j
  · simp
  rw [← he j (by omega),Nat.cast_succ];ring

variable [CharZero M]

theorem nonzero (h : Special r u) (hr : 0 < r) {j : ℕ} (hj : j ≤ m) :
    (rev u).coeff j ≠ 0 := by
  induction j with
  | zero => rw [rev_zero];exact one_ne_zero
  | succ j ih =>
    intro he
    have hh := h.recurrence (show j < m by omega)
    rw [he,zero_mul] at hh
    exact mul_ne_zero (ih (by omega)) (by exact_mod_cast (show j+r ≠ 0 by omega)) hh.symm

theorem value_ne (h : Special r u) (hr : 0 < r) (i : Fin m) : u i ≠ 0 := by
  have hn := h.nonzero hr le_rfl
  rw [rev_coeff u le_rfl,tsub_self,coeff_zero_eq_eval_zero,pointsPolynomial,eval_prod] at hn
  intro hi
  exact hn (prod_eq_zero (mem_univ i) (by simp [hi]))

theorem permute (h : Special r u) (hv : Special r v) (hi : Function.Injective u) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, v (e i) = u i :=
  label_moments hi fun j => (h j).trans (hv j).symm

end Special

end Septic.Cost

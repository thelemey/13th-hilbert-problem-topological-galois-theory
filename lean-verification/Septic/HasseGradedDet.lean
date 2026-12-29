import Septic.HasseGraded
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Записка 55. §5. Взятие верхнего коэффициента коммутирует с определителем при заданной границе степени каждого столбца. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {k : Type} [Field k] {p q : k[X]} {a b : k} {n m i : ℕ}

namespace InfinityChart

theorem graded_prod {ι : Type} (s : Finset ι) (f : ι → k[X]) (d : ι → ℕ) (g : ι → k)
    (h : ∀ i, Graded (f i) (d i) (g i)) :
    Graded (∏ i ∈ s, f i) (∑ i ∈ s, d i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,prod_empty];exact graded_one
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi]
    exact (h i).mul ih

theorem graded_sum {ι : Type} (s : Finset ι) (f : ι → k[X]) (n : ℕ) (g : ι → k)
    (h : ∀ i, Graded (f i) n (g i)) :
    Graded (∑ i ∈ s, f i) n (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact graded_zero _
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

theorem graded_det {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι k[X])
    (d : ι → ℕ) (B : Matrix ι ι k) (h : ∀ i j, Graded (A i j) (d j) (B i j)) :
    Graded A.det (∑ j, d j) B.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  apply graded_sum
  intro σ
  have he := graded_prod univ (fun j => A (σ j) j) d (fun j => B (σ j) j)
    (fun j => h (σ j) j)
  simpa only [map_intCast] using he.scale ((Equiv.Perm.sign σ).val : k)

theorem graded_unshift (h : Graded (p * X^m) (n+m) a) : Graded p n a := by
  refine ⟨?_,by rw [← h.2,coeff_mul_X_pow]⟩
  by_cases hp : p = 0
  · simp [hp]
  have hi := h.1
  rw [natDegree_mul hp (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hi
  omega

end InfinityChart

end Septic.HasseWitt

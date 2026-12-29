import Septic.HasseStaircase

/-! Записка 55. §4. Разложение интерполяционного произведения по 5040 мономам и совместимость коэффициентов с автоморфизмами. -/
namespace Septic.HasseWitt
open Finset Polynomial Equiv
open scoped Classical
variable {M : Type} [Field M] {z : Label → M}

namespace Interpolation

noncomputable def factor (y : Label → M) (s : Finset Label) : M[X] :=
  ∏ j ∈ s, (C (y j) - X)

noncomputable def dual (y : Label → M) (u : Index) : M :=
  ∏ i, (factor y (Ioi i)).coeff (u i).val

theorem degree_factor (y : Label → M) (s : Finset Label) : (factor y s).natDegree ≤ s.card := by
  unfold factor
  refine le_trans (natDegree_prod_le ..) ?_
  simpa using sum_le_sum (s:=s) (fun j _ =>
    (natDegree_sub_le (C (y j)) X).trans (show max (C (y j)).natDegree (X:M[X]).natDegree ≤ 1 by simp))

theorem row_expansion (y : Label → M) (i : Label) (x : M) :
    ∏ j ∈ Ioi i, (y j - x) =
    ∑ e : Fin (Bound i + 1), (factor y (Ioi i)).coeff e.val * x^e.val := by
  have he := eval_eq_sum_range' (Nat.lt_succ_of_le (degree_factor y (Ioi i))) x
  rw [← Fin.sum_univ_eq_sum_range] at he
  simpa [factor,eval_prod] using he

theorem expansion (z y : Label → M) :
    cross z y = ∑ u : Index, dual y u * mon z u := by
  unfold cross
  simp_rw [row_expansion y]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun u _ => prod_mul_distrib

theorem map_dual {N : Type} [Field N] (f : M →+* N) (y : Label → M) (u : Index) :
    f (dual y u) = dual (f ∘ y) u := by
  rw [dual,dual,map_prod]
  apply prod_congr rfl
  intro i _
  rw [← coeff_map]
  simp [factor,Polynomial.map_prod,Polynomial.map_sub]

end Interpolation

end Septic.HasseWitt

import Septic.VandermondeSign
import Mathlib.Algebra.Polynomial.BigOperators

/-! Записка 55. §4. Интерполяция на упорядочениях. Произведение, зануляющее все нетождественные перестановки. -/
namespace Septic.HasseWitt
open Finset Polynomial Equiv
open scoped Classical
variable {M : Type} [Field M] {z : Label → M}

namespace Interpolation

abbrev Bound (i : Label) := (Ioi i).card
abbrev Index := (i : Label) → Fin (Bound i + 1)

def weight (u : Index) := ∑ i, (u i).val

theorem size : Fintype.card Index = 5040 := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  decide

theorem total : ∑ i : Label, Bound i = 21 := by decide

theorem weight_le (u : Index) : weight u ≤ 21 := by
  rw [← total]
  exact sum_le_sum fun i _ => Nat.le_of_lt_succ (u i).isLt

def mon (z : Label → M) (u : Index) : M := ∏ i, z i ^ (u i).val

def cross (z y : Label → M) : M := ∏ i, ∏ j ∈ Ioi i, (y j - z i)

theorem cross_self (z : Label → M) : cross z z = delta z := by
  rw [delta,Matrix.det_vandermonde,cross]

theorem lowered {g : Perm Label} (hg : g ≠ 1) : ∃ i, g i < i := by
  by_contra! h
  have he : ∑ i, (g i).val = ∑ i : Label, i.val := Equiv.sum_comp g Fin.val
  have hh (i : Label) : i.val = (g i).val :=
    (sum_eq_sum_iff_of_le (s:=univ) (fun j _ => Fin.le_def.mp (h j))).mp he.symm i (mem_univ i)
  exact hg (Equiv.ext fun i => Fin.ext (hh i).symm)

theorem cross_other {g : Perm Label} (hg : g ≠ 1) (z : Label → M) :
    cross z (z ∘ g) = 0 := by
  obtain ⟨i,hi⟩ := lowered hg
  refine prod_eq_zero (mem_univ (g i)) (prod_eq_zero (mem_Ioi.mpr hi) ?_)
  exact sub_self _

end Interpolation

end Septic.HasseWitt
